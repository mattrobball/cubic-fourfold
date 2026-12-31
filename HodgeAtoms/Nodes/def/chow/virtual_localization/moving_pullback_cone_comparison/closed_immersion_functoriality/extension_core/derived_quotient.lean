module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_exists
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_quotient
public section
universe w
open CategoryTheory Limits CochainComplex DerivedCategory
namespace HodgeAtoms

/-- A derived commutative square admits a coherent comparison inducing
an epimorphism on the quotient, with the prescribed restriction on the right. -/
theorem coneSpecialization_derivedQuotient {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    [IsGrothendieckAbelian.{w} B]
    {K L X Y : CochainComplex B ℤ}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0] [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    (f : K ⟶ L) {P C : B} (g : L.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0)
    (hf : IsIso (f.f 0)) (hs' : (ShortComplex.mk (f.f (-1)) g zero).ShortExact)
    (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0)
    {d : X ⟶ Y} {a : Q.obj K ⟶ Q.obj X} {b : Q.obj L ⟶ Q.obj Y}
    (comm : Q.map f ≫ b = a ≫ Q.map d)
    (hb : Epi ((homologyFunctor B (-1)).map b))
    (ha : Epi ((homologyFunctor B 0).map a))
    (hm : Mono ((homologyFunctor B 0).map b))
    (p : Q.obj (mappingCone d) ⟶ (DerivedCategory.singleFunctor B (-1)).obj C)
    (hp : Epi ((homologyFunctor B (-1)).map p)) :
    let u := HomologicalComplex.mkHomToSingle g hg
    let e := (singleFunctorIsoCompQ B (-1)).app P
    ∃ (c : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d)) (w : f ≫ u = 0) (l : P ⟶ C), CoherentConeMap f d a b c ∧ Epi l ∧
      Q.map (mappingCone.descShortComplex (ShortComplex.mk f u w)) ≫ e.inv ≫
        (DerivedCategory.singleFunctor B (-1)).map l = c ≫ p ∧
      Q.map u ≫ e.inv ≫ (DerivedCategory.singleFunctor B (-1)).map l =
        b ≫ Q.map (mappingCone.inr d) ≫ p := by
  intro u e
  obtain ⟨U,V,r,s,t,hU,hV,hs,ht,⟨H⟩⟩ := CoherentConeMap.replacement d
  have h := CoherentConeMap.ofHomotopy H
  obtain ⟨a',b',ea,eb,⟨G⟩⟩ := CoherentConeMap.represent (f := f) (d := r)
    (a := a ≫ Q.map s) (b := b ≫ Q.map t)
    (by rw [← Category.assoc,comm,Category.assoc,h.comm,Category.assoc])
  let k := Q.map (mappingCone.mapOfHomotopy H)
  let c := Q.map (mappingCone.mapOfHomotopy G) ≫ inv k
  have hc : CoherentConeMap f d a b c := by
    have he := (CoherentConeMap.ofHomotopy G).comp h.inv
    rw [ea,eb,Category.assoc,Category.assoc,IsIso.hom_inv_id,IsIso.hom_inv_id,
      Category.comp_id,Category.comp_id] at he
    exact he
  obtain ⟨w,l,hl,eq,_⟩ := coneSpecialization_coneQuotient f g zero hf hs' hg G
    (by rw [eb,Functor.map_comp]; infer_instance)
    (by rw [ea,Functor.map_comp]; infer_instance)
    (by rw [eb,Functor.map_comp]; infer_instance)
    (inv k ≫ p) (by rw [Functor.map_comp]; infer_instance)
  have eq' : Q.map (mappingCone.descShortComplex (ShortComplex.mk f u w)) ≫ e.inv ≫
      (DerivedCategory.singleFunctor B (-1)).map l = c ≫ p := by
    unfold c
    rw [Category.assoc]
    exact eq
  refine ⟨c,w,l,hc,hl,eq',?_⟩
  have ht' : Q.map (mappingCone.inr f) ≫
      Q.map (mappingCone.descShortComplex (ShortComplex.mk f u w)) = Q.map u := by
    rw [← Functor.map_comp]
    exact congrArg Q.map (mappingCone.inr_descShortComplex (ShortComplex.mk f u w))
  rw [← ht',Category.assoc,eq',← Category.assoc,hc.inr,Category.assoc]
end HodgeAtoms
