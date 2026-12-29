import GaussianComparison.Attention.ShortcutPassageInputs
namespace GaussianComparison.Attention.Shortcut
noncomputable section

structure CaptureRow where
  seed : PassageSeed
  switchAt : ℕ
  hit : ℕ
  afterSwitch : ℕ
  semanticHit : Bool
  semanticLimit : Bool

/-- The nine rows of Proposition 9.3, including the proposed witness times. -/
def captureRows : List CaptureRow := [
  ⟨.s100,106,146,3288,false,true⟩,
  ⟨.s101,94,131,2257,false,true⟩,
  ⟨.s103,74,130,2864,false,false⟩,
  ⟨.s103,106,162,3222,true,false⟩,
  ⟨.s103,107,163,2179,true,true⟩,
  ⟨.s103,154,163,1733,true,true⟩,
  ⟨.s105,161,166,1980,true,false⟩,
  ⟨.s105,162,166,2266,true,false⟩,
  ⟨.s105,163,166,1684,true,true⟩]

def offIndex : PassageSeed → ℕ
  | .s100 => 3282
  | .s101 => 2690
  | .s103 => 2813
  | .s105 => 2767

def restoreLength : PassageSeed → ℕ
  | .s100 => 1414
  | .s101 => 1027
  | .s103 => 1333
  | .s105 => 1258

def reportedBound : PassageSeed → ℕ
  | .s100 => 3300
  | .s101 => 2700
  | .s103 => 2900
  | .s105 => 2800

def CaptureRow.check (j : CaptureRow) :=
  SingleWitness (passageDesign j.seed) 0.0025 passageU passageV passageStart
    j.switchAt j.hit (j.switchAt+j.afterSwitch) j.semanticHit j.semanticLimit

def CaptureRow.result (j : CaptureRow) :=
  SwitchResult (passageDesign j.seed) 0.0025 passageU passageV passageStart
    j.switchAt j.hit j.semanticHit j.semanticLimit

def semanticTail (s : PassageSeed) (J : ℕ) :=
  ∀ K ≥ J, RankedLimit (update (passageDesign s) 0.0025 passageU) passageU passageV true
    (switchRun (passageDesign s) 0.0025 passageU passageStart K)

def CaptureChecks :=
  (∀ j ∈ captureRows, CaptureRow.check j) ∧
    ∀ s, TailWitness (passageDesign s) 0.0025 passageU passageV passageStart
      (offIndex s) (restoreLength s)

/-- Paper VII, Proposition 9.3. The external interval run does not inhabit CaptureChecks. -/
def CaptureClaim :=
  (∀ j ∈ captureRows, CaptureRow.result j) ∧ ∀ s, semanticTail s (reportedBound s)

theorem CaptureChecks.outcomes (h : CaptureChecks) :
    (∀ j ∈ captureRows, CaptureRow.result j) ∧ ∀ s, semanticTail s (offIndex s) :=
  ⟨fun j hj => SingleWitness.sound (h.1 j hj) passage_axes,
    fun s _ hk => TailWitness.sound (h.2 s) passage_axes hk⟩

theorem CaptureChecks.table (h : CaptureChecks) : CaptureClaim := by
  refine ⟨h.outcomes.1,fun s K hk => h.outcomes.2 s K (le_trans ?_ hk)⟩
  cases s <;> decide
end
end GaussianComparison.Attention.Shortcut
