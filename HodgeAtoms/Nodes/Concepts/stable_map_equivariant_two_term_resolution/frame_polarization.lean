module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.torus_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.restrict_group
public import HodgeAtoms.Nodes.def.stack_layer.split_torus_over_spec_iso

public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- For a smooth projective complex variety acted on by a torus identified with the standard split torus of finite rank, every invertible sheaf has a coherent linearization for the given action. -/
theorem stableFramePolarizationLinearization (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) [act : ModObj T.X Y.over]
    {r : ℕ} (e : T ≅ splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r)))
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) :
    Nonempty (CoherentLinearizationGeneral (G := T.X) Y.structureMap L.obj) := by
  let f := e ≪≫ splitTorusOverSpecIso ℂ (ULift.{0} (Fin r))
  let b := Mod.scalarRestriction f.inv.hom.hom Y.over
  obtain ⟨lin⟩ := TorusLinearization.exists_coherentLinearization (r := r) Y L
  have h : Mod.scalarRestriction f.hom.hom.hom Y.over = act := by
    have ext (u v : ModObj T.X Y.over) (he : u.smul = v.smul) : u = v := by
      cases u
      cases v
      congr
    have ff : f.hom.hom.hom ≫ f.inv.hom.hom = 𝟙 T.X :=
      congrArg (fun z => z.hom.hom) f.hom_inv_id
    apply ext
    simp only [Mod.scalarRestriction_smul, b]
    rw [← Category.assoc, ← MonoidalCategory.MonoidalLeftAction.comp_actionHomLeft, ff]
    simp
  obtain ⟨l, -⟩ := CoherentLinearizationGeneral.exists_restrictGroup f.hom.hom.hom
    Y.structureMap lin
  exact h ▸ (show @Nonempty (@CoherentLinearizationGeneral _ T.X _ _ Y.structureMap
    (Mod.scalarRestriction f.hom.hom.hom Y.over) L.obj) from ⟨l⟩)

end HodgeAtoms
