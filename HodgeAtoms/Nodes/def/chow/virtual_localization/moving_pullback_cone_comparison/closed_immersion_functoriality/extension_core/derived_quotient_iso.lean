module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.derived_quotient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_quotient
public section
universe w
open CategoryTheory Limits CochainComplex DerivedCategory
namespace HodgeAtoms

/-- Change representatives of the derived square, keeping the comparison with the source. -/
theorem coneSpecialization_derivedQuotientIso {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    [IsGrothendieckAbelian.{w} B]
    {K L X Y : CochainComplex B ℤ}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0] [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    (f : K ⟶ L) {P C : B} (g : L.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
    (hf : IsIso (f.f 0)) (hs' : (ShortComplex.mk (f.f (-1)) g zero).ShortExact)
    (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0)
    {d : X ⟶ Y} {U V Z : DerivedCategory B}
    (cmp : Z ⟶ Q.obj K) [IsIso cmp] (a : Z ⟶ U) (b : Q.obj L ⟶ V) (D : U ⟶ V)
    (comm : (cmp ≫ Q.map f) ≫ b = a ≫ D)
    (η : Q.obj X ≅ U) (θ : Q.obj Y ≅ V) (hd : Q.map d ≫ θ.hom = η.hom ≫ D)
    (hb : Epi ((homologyFunctor B (-1)).map b))
    (ha : Epi ((homologyFunctor B 0).map a))
    (hm : Mono ((homologyFunctor B 0).map b))
    (p : Q.obj (mappingCone d) ⟶ (DerivedCategory.singleFunctor B (-1)).obj C)
    (hp : Epi ((homologyFunctor B (-1)).map p)) :
    let u := HomologicalComplex.mkHomToSingle g hg
    let e := (singleFunctorIsoCompQ B (-1)).app P
    let b' := b ≫ θ.inv
    ∃ (a' : Q.obj K ⟶ Q.obj X) (c : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d))
      (w : f ≫ u = 0) (l : P ⟶ C), cmp ≫ a' = a ≫ η.inv ∧
      CoherentConeMap f d a' b' c ∧ Epi l ∧
      Q.map (mappingCone.descShortComplex (ShortComplex.mk f u w)) ≫ e.inv ≫
        (DerivedCategory.singleFunctor B (-1)).map l = c ≫ p ∧
      Q.map u ≫ e.inv ≫ (DerivedCategory.singleFunctor B (-1)).map l =
        b' ≫ Q.map (mappingCone.inr d) ≫ p := by
  intro u e b'
  let a' := inv cmp ≫ a ≫ η.inv
  have ha' : cmp ≫ a' = a ≫ η.inv := IsIso.hom_inv_id_assoc _ _
  have h : Q.map f ≫ b' = a' ≫ Q.map d := by
    apply (cancel_epi cmp).mp
    apply (cancel_mono θ.hom).mp
    unfold b'
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hd]
    rw [← Category.assoc, comm, ← Category.assoc cmp a', ha',
      Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨c,w,l,hc,hl,eq,eq'⟩ := coneSpecialization_derivedQuotient f g zero hf hs' hg h
    (by unfold b'; rw [Functor.map_comp]; infer_instance)
    (by unfold a'; rw [Functor.map_comp,Functor.map_comp]; infer_instance)
    (by unfold b'; rw [Functor.map_comp]; infer_instance) p hp
  exact ⟨a',c,w,l,ha',hc,hl,eq,eq'⟩
end HodgeAtoms
