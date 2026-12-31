module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import Mathlib.CategoryTheory.Comma.Arrow

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

/-- A comparison of a lifted arrow with the direct image of an arrow between
quasi-coherent modules gives a comparison after étale realization. -/
theorem etaleRealization_arrow_of_directImage {W : Scheme.{u}}
    {A B : W.Modules} (f : A ⟶ B)
    {C D : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor))}
    (g : C ⟶ D) (hC : C.IsQuasicoherent) (hD : D.IsQuasicoherent)
    (e : Arrow.mk ((nativeZariskiModuleLift W).map f) ≅
      Arrow.mk ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W)).map g)) :
    let R := nativeZariskiModuleLift W ⋙
      Sheaf.modulePullback.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} W).1
        (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism W)
    Nonempty (Arrow.mk (R.map f) ≅ Arrow.mk g) := by
  have lift {S T : Type (u + 2)} [Category.{u + 1} S] [Category.{u + 1} T]
      {L : S ⥤ T} {P : T ⥤ S} (adj : L ⊣ P)
      {a b : S} {c d : T} (i : a ⟶ b) (j : c ⟶ d)
      (k : Arrow.mk i ≅ Arrow.mk (P.map j))
      [IsIso (adj.counit.app c)] [IsIso (adj.counit.app d)] :
      Nonempty (Arrow.mk (L.map i) ≅ Arrow.mk j) := by
    let v : Arrow.mk (L.map i) ≅ Arrow.mk (L.map (P.map j)) := L.mapArrow.mapIso k
    exact ⟨v ≪≫ Arrow.isoMk' _ _ (asIso (adj.counit.app c)) (asIso (adj.counit.app d))
      (adj.counit.naturality j).symm⟩
  have := (etaleZariskiQcEquivalenceData W).2.1 C hC
  have := (etaleZariskiQcEquivalenceData W).2.1 D hD
  exact lift (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism W))
    ((nativeZariskiModuleLift W).map f) g e

end HodgeAtoms.Stack
