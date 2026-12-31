module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.projection_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_epi
public section
open CategoryTheory Limits CochainComplex DerivedCategory
namespace HodgeAtoms

/-- Retain the cone equation for the chosen homotopy. Restriction along
the right inclusion gives the usual quotient square. -/
theorem coneSpecialization_coneQuotient {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L X Y : CochainComplex B ℤ}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0] [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    (f : K ⟶ L) {P C : B} (g : L.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
    (hf : IsIso (f.f 0)) (hs : (ShortComplex.mk (f.f (-1)) g zero).ShortExact)
    (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0)
    {d : X ⟶ Y} {a : K ⟶ X} {b : L ⟶ Y} (H : Homotopy (f ≫ b) (a ≫ d))
    (hb : Epi ((homologyFunctor B (-1)).map (Q.map b)))
    (ha : Epi ((homologyFunctor B 0).map (Q.map a)))
    (hm : Mono ((homologyFunctor B 0).map (Q.map b)))
    (p : Q.obj (mappingCone d) ⟶ (DerivedCategory.singleFunctor B (-1)).obj C)
    (hp : Epi ((homologyFunctor B (-1)).map p)) :
    let u := HomologicalComplex.mkHomToSingle g hg
    let e := (singleFunctorIsoCompQ B (-1)).app P
    ∃ (w : f ≫ u = 0) (l : P ⟶ C), Epi l ∧
      Q.map (mappingCone.descShortComplex (ShortComplex.mk f u w)) ≫ e.inv ≫
        (DerivedCategory.singleFunctor B (-1)).map l = Q.map (mappingCone.mapOfHomotopy H) ≫ p ∧
      Q.map u ≫ e.inv ≫ (DerivedCategory.singleFunctor B (-1)).map l =
        Q.map b ≫ Q.map (mappingCone.inr d) ≫ p := by
  intro u e
  obtain ⟨w,hw⟩ := coneSpecialization_projectionIso f g zero hf hs hg
  let t := Q.map (mappingCone.descShortComplex (ShortComplex.mk f u w))
  have : IsIso t := hw
  let S := DerivedCategory.singleFunctor B (-1)
  let c := Q.map (mappingCone.mapOfHomotopy H)
  let l := S.preimage (e.hom ≫ inv t ≫ c ≫ p)
  have hl : S.map l = e.hom ≫ inv t ≫ c ≫ p := S.map_preimage _
  have eq : t ≫ e.inv ≫ S.map l = c ≫ p := by
    rw [hl,Iso.inv_hom_id_assoc,IsIso.hom_inv_id_assoc]
  refine ⟨w,l,?_,eq,?_⟩
  · let F := homologyFunctor B (-1)
    have : Epi (F.map c) := coneSpecialization_coneEpi H hb ha hm
    have : Epi (F.map p) := hp
    have : Epi (F.map (S.map l)) := by
      rw [hl,Functor.map_comp,Functor.map_comp,Functor.map_comp]
      infer_instance
    let i := singleFunctorCompHomologyFunctorIso B (-1)
    have he : F.map (S.map l) ≫ (i.app C).hom = (i.app P).hom ≫ l := i.hom.naturality l
    have : Epi ((i.app P).hom ≫ l) := he ▸ (inferInstance : Epi (F.map (S.map l) ≫ (i.app C).hom))
    exact epi_of_epi (i.app P).hom l
  · have ht : Q.map (mappingCone.inr f) ≫ t = Q.map u := by
      unfold t
      rw [← Functor.map_comp]
      exact congrArg Q.map (mappingCone.inr_descShortComplex (ShortComplex.mk f u w))
    rw [← ht,Category.assoc,eq,← Category.assoc]
    unfold c
    rw [← Functor.map_comp,mappingCone.triangleMapOfHomotopy_comm₂,Functor.map_comp,Category.assoc]
end HodgeAtoms
