import GaussianComparison.Attention.ShortcutDelayTrim
namespace GaussianComparison.Attention.Shortcut
open Real Set
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : TrainingPairs E n} {u v w : E} {R B Z p A σ : ℝ}

def axisPatch (A : ℝ) := {z : ℝ × ℝ | |sumRead z| < 1 ∧ A < diffRead z 0 ∧ diffRead z 0 < A+1}

theorem axis_open (A : ℝ) : IsOpen (axisPatch A) := by
  unfold axisPatch sumRead diffRead
  simp only [Set.ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))

theorem axis_nonempty (A : ℝ) : (axisPatch A).Nonempty := by
  let a := (A+1/2)*√2/2
  have he : diffRead (a,-a) 0 = A+1/2 := by
    unfold diffRead a
    dsimp
    field_simp
    ring
  refine ⟨(a,-a),by simp [sumRead],?_⟩
  rw [he]
  constructor <;> linarith

theorem cap_fields (hv : ‖v‖ = 1) (ho : ⟪u,v⟫_ℝ = 0)
    (hw : ‖w‖/2 ≤ |⟪v,w⟫_ℝ|) (ha : 12 ≤ A) (hl : 12 ≤ A*‖w‖)
    (hb : (A+2)*‖w‖ ≤ B) {a : E × E} (hp : readPair v a ∈ axisPatch A)
    (he : FieldBox u (w-⟪v,w⟫_ℝ • v) a ‖w‖) :
    FieldBox u w a B ∧ 4 ≤ |diffField u w a| ∧ 2*|sumField w a| ≤ |diffField u w a| := by
  let t := ⟪v,w⟫_ℝ
  have ht : |t| ≤ ‖w‖ := (abs_real_inner_le_norm v w).trans (by rw [hv,one_mul])
  have hx : sumField (t • v) a = t*sumRead (readPair v a) := by
    simp only [sumField,readPair,field,sumRead,innerSL_apply_apply,real_inner_smul_left]
    ring
  have hy : diffField u (t • v) a = t*diffRead (readPair v a) 0 := by
    simp only [diffField,readPair,field,diffRead,innerSL_apply_apply,real_inner_smul_left,
      real_inner_smul_right,ho]
    ring
  change FieldBox u (w-t • v) a ‖w‖ at he
  unfold FieldBox at he
  rw [(fields_sub u w (t • v) a).1,(fields_sub u w (t • v) a).2,hx,hy] at he
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hh := (abs_sub_abs_le_abs_sub _ _).trans he.1
  rw [abs_mul] at hh
  have hi : |sumField w a| ≤ 2*‖w‖ := by
    linarith [mul_le_mul ht h₁.le (abs_nonneg _) (norm_nonneg _)]
  have hj := abs_abs_sub_abs_le_abs_sub (diffField u w a) (t*diffRead (readPair v a) 0)
  have hk := abs_le.mp (hj.trans he.2)
  rw [abs_mul,abs_of_pos (by linarith : 0 < diffRead (readPair v a) 0)] at hk
  have h₄ := mul_le_mul hw h₂.le (by linarith) (abs_nonneg _)
  have h₅ := mul_le_mul ht h₃.le (by linarith) (norm_nonneg _)
  change ‖w‖/2*A ≤ |t| * diffRead (readPair v a) 0 at h₄
  have hm := mul_le_mul_of_nonneg_right ha (norm_nonneg w)
  have hn := norm_nonneg w
  exact ⟨⟨by linarith,by linarith [hk.2]⟩,by linarith [hk.1],by linarith [hk.1]⟩

theorem FieldBound.cap_many (hf : FieldBound X 1.14) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ = 1) (ho : ⟪u,v⟫_ℝ = 0)
    (hs : 0 < σ) (hs' : σ ≤ 0.25) (hn : ¬SeparatedDir v w σ)
    (ha : 12 ≤ A) (hl : 12 ≤ A*‖w‖) (hb : (A+2)*‖w‖ ≤ B)
    (hb' : 1 ≤ B) (hz : 1000*B^2 ≤ Z) (hc : 80*σ^2 ≤ p)
    (hm : ManyIn {a | readPair v a ∈ axisPatch A} p X) :
    ManyIn {a | Responds v u w B (exp (-Z)) a} (p/2) X := by
  have hw : 0 < ‖w‖ := pos_of_mul_pos_right (by linarith : 0 < A*‖w‖) (by linarith)
  obtain ⟨he,ht⟩ := cap_decomposition hv hw hs hs' hn
  have hi : 20*‖w-⟪v,w⟫_ℝ • v‖^2 ≤ p*‖w‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖w‖)]
  apply hf.trim hu hw hi hm
  intro a h h'
  obtain ⟨hx,hy,hh⟩ := cap_fields hv ho ht ha hl hb h h'
  exact ⟨hx,saturated_responds hb' hz hx.2 hy hh _⟩


theorem FieldBound.small_many (hf : FieldBound X 1.14) (hu : ‖u‖ ≤ 1)
    (hb : 1 ≤ B) (hz : 1000*B^2 ≤ Z) (hw : 20*‖w‖^2 ≤ p*0.000001^2)
    (hm : ManyIn {a | readPair v a ∈ asymPatch} p X) :
    ManyIn {a | Responds v u w B (exp (-Z)) a} (p/2) X := by
  apply hf.trim hu (by norm_num) hw hm
  intro a ha hi
  exact ⟨⟨hi.1.trans (by linarith),hi.2.trans (by linarith)⟩,
    small_responds ha hi.1 hi.2 hb hz⟩

end
end GaussianComparison.Attention.Shortcut
