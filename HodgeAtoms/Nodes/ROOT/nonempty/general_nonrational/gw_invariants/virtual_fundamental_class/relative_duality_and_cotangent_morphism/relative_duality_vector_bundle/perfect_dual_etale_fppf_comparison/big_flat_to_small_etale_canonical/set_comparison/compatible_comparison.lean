module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.ringedDirectImageBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.set_comparison.transformation_equiv

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.Sheaf

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Let the sections over `U` of the direct images of sheaves of sets be naturally the sections
over `V`. For a sheaf of rings the resulting bijection is a ring isomorphism. -/
theorem exists_ringEquiv_of_setComparison (g : GeometricMorphism J K) (U : C) (V : D)
    (d : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op U) ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op V))
    (T : Sheaf K CommRingCat.{w}) :
    ∃ e : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op U) ≃+* T.obj.obj (op V),
      ∀ x, e x = d.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T) x := by
  letI : PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts g.R := inferInstance
  let R := Stacks.SheafOfModules.Tensor.ringSheaf.{w, w, w} T
  let P := g.R ⋙ sectionsFunctor.{w, w, w} J (op U)
  let Q := sectionsFunctor.{w, w, w} K (op V)
  let θ : P ⟶ Q := { app := fun G => d.hom.app G, naturality := fun G G' φ => d.hom.naturality φ }
  let i := ((ringedDirectImageIsoPushforwardRing g).hom.app T).hom.app (op U)
  let E : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op U) ≃ T.obj.obj (op V) :=
    (d.app ((sheafCompose K (forget CommRingCat.{w})).obj T)).toEquiv
  have hi : ∀ z : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op U), i.hom z = z := fun z =>
    congrArg (fun k => k.hom.app (op U) z) (ringedDirectImageIsoPushforwardRing_forget g T)
  have hadd : ∀ x y : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op U),
      E (x + y) = E x + E y := by
    intro x y
    have h1 : x + y = ringAddObj R P x y :=
      (hi (x + y)).symm.trans ((i.hom.map_add x y).trans
        (congrArg₂ (ringAddObj R P) (hi x) (hi y)))
    refine (congrArg E h1).trans ((ringAddObj_naturality R θ x y).trans ?_)
    exact sectionsFunctor_map_ringAddHom R (op V) _ _
  have hmul : ∀ x y : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op U),
      E (x * y) = E x * E y := by
    intro x y
    have h1 : x * y = ringMulObj R P x y :=
      (hi (x * y)).symm.trans ((i.hom.map_mul x y).trans
        (congrArg₂ (ringMulObj R P) (hi x) (hi y)))
    refine (congrArg E h1).trans ((ringMulObj_naturality R θ x y).trans ?_)
    exact sectionsFunctor_map_ringMulHom R (op V) _ _
  exact ⟨{ E with map_add' := hadd, map_mul' := hmul }, fun x => rfl⟩

/-- **A comparison of sheaves of sets can be adjusted to a given one of sheaves of rings.** Let the
restriction along `p` of the direct image of sheaves of sets be naturally isomorphic to the
restriction along `q`, and let the same hold, by some isomorphism `r`, for sheaves of rings. Then
there is an isomorphism for sheaves of sets which on underlying sheaves of sets is `r`. -/
theorem exists_compatible_setComparison {A : Type*} [Category* A]
    (g : GeometricMorphism J K) (p : A ⥤ C) (q : A ⥤ D)
    (d : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (r : Sheaf.ringedDirectImage g ⋙ sheafToPresheaf J CommRingCat.{w} ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K CommRingCat.{w} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op) :
    ∃ d' : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op,
      ∀ (T : Sheaf K CommRingCat.{w}) (a : A)
        (x : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op (p.obj a))),
        ((r.hom.app T).app (op a)).hom x =
          (d'.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)).app (op a) x := by
  have ex : ∀ (T : Sheaf K CommRingCat.{w}) (a : A), _ := fun T a =>
    exists_ringEquiv_of_setComparison g (p.obj a) (q.obj a)
      (Functor.isoWhiskerRight d ((evaluation _ _).obj (op a))) T
  choose e he using ex
  have he1 : ∀ {T T' : Sheaf K CommRingCat.{w}} (φ : T ⟶ T') (a : A)
      (y : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op (p.obj a))),
      e T' a ((((Sheaf.ringedDirectImage g).map φ).hom.app (op (p.obj a))).hom y) =
        (φ.hom.app (op (q.obj a))).hom (e T a y) := by
    intro T T' φ a y
    refine (he T' a _).trans (Eq.trans ?_ (congrArg _ (he T a y)).symm)
    exact congrArg (fun k => k.app (op a) y)
      (d.hom.naturality ((sheafCompose K (forget CommRingCat.{w})).map φ))
  have he2 : ∀ (T : Sheaf K CommRingCat.{w}) {a b : A} (f : a ⟶ b)
      (y : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op (p.obj b))),
      e T a ((((Sheaf.ringedDirectImage g).obj T).obj.map (p.map f).op).hom y) =
        (T.obj.map (q.map f).op).hom (e T b y) := by
    intro T a b f y
    refine (he T a _).trans (Eq.trans ?_ (congrArg _ (he T b y)).symm)
    exact congrArg (fun k => k y)
      ((d.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)).naturality f.op)
  let ρ : ∀ (T : Sheaf K CommRingCat.{w}) (a : A),
      ((Sheaf.ringedDirectImage g).obj T).obj.obj (op (p.obj a)) ≃+* T.obj.obj (op (q.obj a)) :=
    fun T a => ((r.app T).app (op a)).commRingCatIsoToRingEquiv
  have hρ1 : ∀ {T T' : Sheaf K CommRingCat.{w}} (φ : T ⟶ T') (a : A)
      (y : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op (p.obj a))),
      ρ T' a ((((Sheaf.ringedDirectImage g).map φ).hom.app (op (p.obj a))).hom y) =
        (φ.hom.app (op (q.obj a))).hom (ρ T a y) := fun φ a y =>
    congrArg (fun k => (k.app (op a)).hom y) (r.hom.naturality φ)
  have hρ2 : ∀ (T : Sheaf K CommRingCat.{w}) {a b : A} (f : a ⟶ b)
      (y : ((Sheaf.ringedDirectImage g).obj T).obj.obj (op (p.obj b))),
      ρ T a ((((Sheaf.ringedDirectImage g).obj T).obj.map (p.map f).op).hom y) =
        (T.obj.map (q.map f).op).hom (ρ T b y) := fun T a b f y =>
    congrArg (fun k => k.hom y) ((r.hom.app T).naturality f.op)
  obtain ⟨τ, h1, h2, h3⟩ := exists_setTransformation_equiv K q
    (fun T a => (e T a).symm.trans (ρ T a))
    (fun {T T'} φ a x => by
      have h : (e T' a).symm ((φ.hom.app (op (q.obj a))).hom x) =
          (((Sheaf.ringedDirectImage g).map φ).hom.app (op (p.obj a))).hom ((e T a).symm x) :=
        (e T' a).symm_apply_eq.2
          ((congrArg _ ((e T a).apply_symm_apply x)).symm.trans (he1 φ a _).symm)
      exact (congrArg (ρ T' a) h).trans (hρ1 φ a _))
    (fun T a b f x => by
      have h : (e T a).symm ((T.obj.map (q.map f).op).hom x) =
          (((Sheaf.ringedDirectImage g).obj T).obj.map (p.map f).op).hom ((e T b).symm x) :=
        (e T a).symm_apply_eq.2
          ((congrArg _ ((e T b).apply_symm_apply x)).symm.trans (he2 T f _).symm)
      exact (congrArg (ρ T a) h).trans (hρ2 T f _))
  let t : sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op :=
    NatIso.ofComponents
      (fun G => NatIso.ofComponents (fun a => (τ G a.unop).toIso)
        (fun {a b} f => by ext x; exact h2 G f.unop x))
      (fun {G G'} φ => by ext a x; exact h1 φ a.unop x)
  refine ⟨d ≪≫ t, fun T a x => ?_⟩
  have h4 : τ ((sheafCompose K (forget CommRingCat.{w})).obj T) a (e T a x) = ρ T a x :=
    (h3 T a (e T a x)).trans (congrArg (ρ T a) ((e T a).symm_apply_apply x))
  exact h4.symm.trans (congrArg (τ _ a) (he T a x))

end HodgeAtoms.Stack
