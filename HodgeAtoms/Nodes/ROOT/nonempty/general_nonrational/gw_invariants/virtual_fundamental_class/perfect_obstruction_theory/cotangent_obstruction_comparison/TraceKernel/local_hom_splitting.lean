module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_sections

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The section of `D ⊗ U` attached to a local splitting of `p : U ⟶ Y` maps to the
section of `D ⊗ Y` given by coevaluation. -/
theorem localHom_sections_splitting
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}
    (D Y : SheafOfModules.{u} (ringCatSheaf R)) [ExactPairing D Y]
    {U : SheafOfModules.{u} (ringCatSheaf R)} (p : U ⟶ Y) (V : C)
    (t : Y.over V ⟶ U.over V) (ht : t ≫ p.over V = 𝟙 _) :
    (D ◁ p).val.app (op V) ((exists_localHom_sections D Y).choose U V t) =
      (η_ D Y).val.app (op V) (1 : R.obj.obj (op V)) := by
  have h := (exists_localHom_sections D Y).choose_spec
  exact (h.2.1 p V t).trans ((congrArg _ ht).trans (h.1 V))

end HodgeAtoms.Stack
