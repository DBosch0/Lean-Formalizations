import GaussianComparison.Attention.ShortcutPassageStep
import GaussianComparison.Attention.ShortcutOpenWitness
namespace GaussianComparison.Attention.Shortcut
open Metric
noncomputable section

/-- External centre inequalities only. No orbit, derivative bound or basin assumption. -/
def passageRow (s : PassageSeed) (u w y : PassageSpace) (R e q B : ℝ) :=
  ∃ a t, PassageStep s u w y a e R t ∧ q = t+1/10^6 ∧ B = 480*(0.2*a^3+1.3*a)

def passagePath (s : PassageSeed) (g : ℕ → PassageSpace) (b : BallTrace PassageSpace)
    (N : ℕ) :=
  ∀ i < N, passageRow s (g i) (b.center i) (b.center (i+1)) (b.rad i) (b.err i)
    (b.qual i) (b.curv i) ∧ b.err i + b.qual i*b.rad i + b.curv i*b.rad i^2 ≤ b.rad (i+1)

def passageEnd (s : PassageSeed) (u w : PassageSpace) (R : ℝ) :=
  ∃ y e q B, passageRow s u w y R e q B ∧ 0 < R ∧ q < 1 ∧ B*R ≤ (1-q)/2 ∧
    1.01*(dist y w+e) < 0.5*(1-q)*R

def passageInit (b : BallTrace PassageSpace) :=
  b.center 0 = passageRounded ∧ 1/10^18 ≤ b.rad 0

def passageFinal (s : PassageSeed) (b : BallTrace PassageSpace) (N : ℕ) (p : Bool) :=
  ∃ R, passageEnd s passageU (b.center N) R ∧ b.rad N ≤ R ∧
    rankGap passageU passageV p (b.center N) R

structure PassageTable : Prop where
  single : ∀ j ∈ captureRows, ∃ b : BallTrace PassageSpace,
    let N := j.switchAt+j.afterSwitch
    j.hit ≤ N ∧ passageInit b ∧ passagePath j.seed (switchGate passageU j.switchAt) b N ∧
    b.Hit passageU passageV j.semanticHit j.hit ∧ passageFinal j.seed b N j.semanticLimit
  tail : ∀ s, ∃ b a : BallTrace PassageSpace,
    passageInit b ∧ passagePath s (fun _ => 0) b (offIndex s) ∧
    b.center (offIndex s) = a.center 0 ∧ b.rad (offIndex s) ≤ a.rad 0 ∧
    passageEnd s 0 (a.center 0) (a.rad 0) ∧
    passagePath s (fun _ => passageU) a (restoreLength s) ∧
    passageFinal s a (restoreLength s) true

variable {s : PassageSeed} {u w y : PassageSpace} {R e q B : ℝ}
    {b : BallTrace PassageSpace} {g : ℕ → PassageSpace} {N : ℕ} {p : Bool}

theorem passageRow.sound (h : passageRow s u w y R e q B) (hu : ‖u‖ ≤ 1) :
    StepTest (update (passageDesign s) 0.0025 u) w y R e q B := by
  obtain ⟨a,t,ht,rfl,rfl⟩ := h
  exact ht.sound hu

theorem passagePath.sound (h : passagePath s g b N) (hg : ∀ i, ‖g i‖ ≤ 1) :
    b.Valid (fun i => update (passageDesign s) 0.0025 (g i)) N :=
  fun i hi => ⟨(h i hi).1.sound (hg i),(h i hi).2⟩

theorem passageEnd.sound (h : passageEnd s u w R) (hu : ‖u‖ ≤ 1) :
    ∃ y e q B, EndCheck (update (passageDesign s) 0.0025 u) w y R e q B := by
  obtain ⟨z,f,t,A,hr,hp,ht,ha,hm⟩ := h
  exact ⟨z,f,t,A,hp,hr.sound hu,ht,ha,hm⟩

theorem passageInit.sound (h : passageInit b) :
    passageStart ∈ closedBall (b.center 0) (b.rad 0) := by
  rw [mem_closedBall,h.1]
  exact passage_rounding.trans h.2

theorem passageFinal.sound (h : passageFinal s b N p) :
    b.Finish N (update (passageDesign s) 0.0025 passageU) passageU passageV p := by
  obtain ⟨r,he,hr,hg⟩ := h
  obtain ⟨z,f,t,A,hz⟩ := he.sound passage_axes.unitU.le
  exact ⟨z,r,f,t,A,hz,hr,hg⟩

theorem PassageTable.checks (h : PassageTable) : CaptureChecks := by
  constructor
  · intro j hj
    obtain ⟨a,ht,hi,hb,hh,hf⟩ := h.single j hj
    exact ⟨a,Nat.le_add_right _ _,ht,hi.sound,
      hb.sound (fun i => passage_cap _ _ i passage_axes.unitU.le),hh,hf.sound⟩
  · intro d
    obtain ⟨a,c,hi,ha,he,hr,ht,hc,hf⟩ := h.tail d
    exact ⟨a,c,hi.sound,ha.sound (by simp),he,hr,ht.sound (by simp),
      hc.sound (fun _ => passage_axes.unitU.le),hf.sound⟩

theorem PassageTable.capture (h : PassageTable) : CaptureClaim := h.checks.table
end
end GaussianComparison.Attention.Shortcut
