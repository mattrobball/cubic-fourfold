module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_nat_iso_comp

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Given degreewise presentations of the three restrictions, choose their
composition isomorphism and the middle truncation comparison together.
For every complex the resulting triangle uses the normalized comparisons
for the two outer restrictions. -/
@[blueprint "good_truncation_restriction_triangle"]
theorem goodTruncationRestrictionTriangle
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
    [HasKernels A] [HasCokernels A] [HasKernels B] [HasCokernels B]
    [HasKernels C] [HasCokernels C]
    (G : A ⥤ B) (S : B ⥤ C) (D : A ⥤ C)
    (hD : D = G ⋙ S)
    (RU : CochainComplex A ℤ ⥤ CochainComplex B ℤ)
    (R : CochainComplex B ℤ ⥤ CochainComplex C ℤ)
    (RV : CochainComplex A ℤ ⥤ CochainComplex C ℤ)
    [G.PreservesZeroMorphisms] [S.PreservesZeroMorphisms] [D.PreservesZeroMorphisms]
    [PreservesFiniteLimits G] [PreservesFiniteLimits S] [PreservesFiniteLimits D]
    [PreservesFiniteColimits G] [PreservesFiniteColimits S] [PreservesFiniteColimits D]
    (hRU : RU = G.mapHomologicalComplex (ComplexShape.up ℤ))
    (hR : R = S.mapHomologicalComplex (ComplexShape.up ℤ))
    (hRV : RV = D.mapHomologicalComplex (ComplexShape.up ℤ))
    : let eU := goodTruncationNatIso G ≪≫
        eqToIso (congrArg (fun F => F ⋙ goodTruncationArrow B) hRU.symm)
      let eV := goodTruncationNatIso D ≪≫
        eqToIso (congrArg (fun F => F ⋙ goodTruncationArrow C) hRV.symm)
      let c := eqToIso (congrArg Functor.mapArrow hD.symm)
      ∃ (a : RU ⋙ R ≅ RV) (e : goodTruncationArrow B ⋙ S.mapArrow ≅ R ⋙ goodTruncationArrow C),
        ∀ K : CochainComplex A ℤ,
          S.mapArrow.map (eU.app K).hom ≫ (e.app (RU.obj K)).hom ≫
            (goodTruncationArrow C).map (a.hom.app K) =
              c.hom.app ((goodTruncationArrow A).obj K) ≫ (eV.app K).hom := by
  subst hD
  subst hRU
  subst hR
  subst hRV
  refine ⟨Iso.refl _, goodTruncationNatIso S, ?_⟩
  intro K
  have hplain :
      S.mapArrow.map ((goodTruncationNatIso G).app K).hom ≫
          ((goodTruncationNatIso S).app
            ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom =
        ((goodTruncationNatIso (G ⋙ S)).app K).hom := by
    rw [goodTruncationNatIso_app, goodTruncationNatIso_app, goodTruncationNatIso_app]
    exact congrArg Iso.hom (goodTruncationArrowMapIso_comp G S K)
  simp only [Iso.app_hom, Iso.trans_hom, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  erw [(goodTruncationArrow C).map_id, Category.comp_id]
  exact hplain

end HodgeAtoms.Stack
