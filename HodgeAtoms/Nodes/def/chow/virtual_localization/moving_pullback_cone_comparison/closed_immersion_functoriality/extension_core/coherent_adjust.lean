module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_diff
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjust_cone_chain
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.single_lift
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.single_homotopy
public section
open CategoryTheory CochainComplex DerivedCategory
universe w

namespace HodgeAtoms
open HomologicalComplex
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_coherentAdjust {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] [IsGrothendieckAbelian.{w} B]
    {K L : CochainComplex B ℤ} [K.IsStrictlyLE 0]
    (f : K ⟶ L) [IsIso (f.f 0)] {P C I J : B} (g : L.X (-1) ⟶ P)
    (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0)
    (i : I ⟶ J) (q : J ⟶ C) (l : P ⟶ C) :
    let S := CochainComplex.singleFunctor B (-1)
    let u := mkHomToSingle g hg
    let e := singleFunctorIsoCompQ B (-1)
    ∀ (a : K ⟶ S.obj I) (b : L ⟶ S.obj J)
      {c : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone (S.map i))}
      (_ : CoherentConeMap f (S.map i) (Q.map a) (Q.map b) c)
      (w : f ≫ u = 0) (w' : S.map i ≫ S.map q = 0),
      Q.map (mappingCone.descShortComplex (ShortComplex.mk f u w)) ≫ (e.app P).inv ≫
        (DerivedCategory.singleFunctor B (-1)).map l =
      c ≫ Q.map (mappingCone.descShortComplex (ShortComplex.mk (S.map i) (S.map q) w')) ≫
          (e.app C).inv →
      ∃ b' : L ⟶ S.obj J, Nonempty (Homotopy b' b) ∧ f ≫ b' = a ≫ S.map i ∧
        b' ≫ S.map q = u ≫ S.map l := by
  intro S u e a b c hc w w' eq
  have he : Q.map (f ≫ b) = Q.map (a ≫ S.map i) := by
    rw [Functor.map_comp,Functor.map_comp,hc.comm]
  obtain ⟨H⟩ := coneSpecialization_singleHomotopy he
  obtain ⟨z,hz⟩ := hc.diff (CoherentConeMap.ofHomotopy H)
  obtain ⟨t,rfl⟩ := coneSpecialization_singleLift (K := K) (J := J) z
  obtain ⟨G,hG⟩ := coneSpecialization_coneAdd H t
  refine coneSpecialization_adjustConeChain f g hg i q l a b G w w' ?_
  rw [eq,hz,hG,Functor.map_add,Functor.map_comp,Functor.map_comp]

end HodgeAtoms
