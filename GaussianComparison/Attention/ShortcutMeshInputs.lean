import GaussianComparison.Attention.ShortcutMeshCheck
import GaussianComparison.Attention.ShortcutMeshVerify
namespace GaussianComparison.Attention.Shortcut

theorem verified_inputs : MeshInputs := by
  constructor
  · unfold meanTarget
    rw [← trueTarget_int.2]
    exact mesh_teacher_verified.mean.integral moment_slices.1 moment_envelopes.1
      (by norm_num [gridScale,meshBias]) (by norm_num [gridScale,meshBias])
  · exact mesh_teacher_verified.xx.integral moment_slices.2.1 moment_envelopes.2.1
      (by norm_num [gridScale,meshBias]) (by norm_num [gridScale,meshBias])
  · exact mesh_teacher_verified.xy.integral moment_slices.2.2.2 moment_envelopes.2.2.2
      (by norm_num [gridScale,meshBias]) (by norm_num [gridScale,meshBias])
  · exact mesh_teacher_verified.yy.integral moment_slices.2.2.1 moment_envelopes.2.2.1
      (by norm_num [gridScale,meshBias]) (by norm_num [gridScale,meshBias])

end GaussianComparison.Attention.Shortcut
