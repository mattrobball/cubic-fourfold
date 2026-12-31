module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

public section

open CategoryTheory Opposite Limits HodgeAtoms.Stack
open scoped TensorProduct

universe u v w

namespace HodgeAtoms.Stack

/-- A derivation of `A` into a module extends along an étale ring map `k : A →+* B` to a
derivation of `B`, compatibly with a `k`-semilinear map of modules. -/
@[blueprint "dm_relative_derivation_descent_tools.extend"]
theorem derivation_exists_extension_of_etale {A B : Type u} [CommRing A] [CommRing B]
    (k : A →+* B) (hk : k.Etale) {M : Type v} {N : Type w} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] (r : M →+ N) (hr : ∀ (a : A) (m : M), r (a • m) = k a • r m)
    (D : Derivation ℤ A M) : ∃ E : Derivation ℤ B N, ∀ a : A, E (k a) = r (D a) := by
  let : Algebra A B := k.toAlgebra
  have : Algebra.Etale A B := hk
  let : Module A N := Module.compHom N k
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let r' : M →ₗ[A] N := { toFun := r, map_add' := map_add r, map_smul' := hr }
  let l : Ω[A⁄ℤ] →ₗ[A] N := r'.comp D.liftKaehlerDifferential
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ A B
  let L : Ω[B⁄ℤ] →ₗ[B] N := (l.liftBaseChange B).comp e.symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D ℤ B), fun a => ?_⟩
  have h₁ : e ((1 : B) ⊗ₜ[A] KaehlerDifferential.D ℤ A a) = KaehlerDifferential.D ℤ B (k a) := by
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  change L (KaehlerDifferential.D ℤ B (k a)) = r (D a)
  rw [← h₁]
  change l.liftBaseChange B (e.symm (e ((1 : B) ⊗ₜ[A] KaehlerDifferential.D ℤ A a))) = r (D a)
  rw [e.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
  exact congrArg r (D.liftKaehlerDifferential_comp_D a)

/-- The inverse image of the representables along a geometric morphism takes a covering sieve to a
locally surjective family: every section is locally the image of a section at a member of the
sieve. -/
@[blueprint "dm_relative_derivation_descent_tools.cover"]
theorem inverseImage_representable_locally_lifts {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {V : C} {S : Sieve V} (hS : S ∈ J V) {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    ∃ R ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), R f → ∃ (V' : C) (a : V' ⟶ V), S a ∧
      ∃ p' : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U'),
        (g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a))).hom.app (op U') p' =
          (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p := by
  let G : C ⥤ Sheaf K (Type w) := yoneda ⋙ presheafToSheaf J (Type w) ⋙ g.L
  -- the sections which are locally images of sections over members of the sieve
  let B : Subfunctor (G.obj V).obj :=
    { obj := fun W => { x | ∃ (V' : C) (a : V' ⟶ V), S a ∧ ∃ x', (G.map a).hom.app W x' = x }
      map := by
        rintro W W' i x ⟨V', a, ha, x', rfl⟩
        exact ⟨V', a, ha, (G.obj V').obj.map i x',
          NatTrans.naturality_apply (G.map a).hom i x'⟩ }
  let H : Sheaf K (Type w) := ⟨(B.sheafify K).toFunctor,
    (isSheaf_iff_isSheaf_of_type _ _).2 (Subfunctor.sheafify_isSheaf B
      ((isSheaf_iff_isSheaf_of_type _ _).1 (G.obj V).property))⟩
  let ι : H ⟶ G.obj V := ⟨(B.sheafify K).ι⟩
  -- the universal section of the direct image of `g⁻¹ V`
  obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g (G.obj V) V
  let univ := e.symm (𝟙 (G.obj V))
  have huniv : ∀ (W : D) (q : (G.obj V).obj.obj (op W)),
      evaluateDirectImageSection g q univ = q := by
    intro W q
    rw [← he univ W q]
    simp only [univ, Equiv.apply_symm_apply]
    rfl
  have hlocal : ∀ ⦃V' : C⦄ (a : V' ⟶ V), S a → ∃ x : (g.R.obj H).obj.obj (op V'),
      (g.R.map ι).hom.app (op V') x = (g.R.obj (G.obj V)).obj.map a.op univ := by
    intro V' a ha
    let l : G.obj V' ⟶ H :=
      ⟨{ app := fun W => TypeCat.ofHom fun x => ⟨(G.map a).hom.app W x,
          B.le_sheafify K W ⟨V', a, ha, x, rfl⟩⟩
         naturality := fun W W' i => by
          ext x
          exact Subtype.ext (NatTrans.naturality_apply (G.map a).hom i x :) }⟩
    obtain ⟨e', he'⟩ := evaluateDirectImageSection_equiv g H V'
    refine ⟨e'.symm l, evaluateDirectImageSection_ext g fun W q => ?_⟩
    rw [evaluateDirectImageSection_map, evaluateDirectImageSection_section_map,
      huniv, ← he' (e'.symm l) W q, Equiv.apply_symm_apply]
    rfl
  -- amalgamate
  have hinj : ∀ (V' : C), Function.Injective ((g.R.map ι).hom.app (op V')) := by
    intro V' x y hxy
    refine evaluateDirectImageSection_ext g fun W q => ?_
    have h := congrArg (evaluateDirectImageSection g q) hxy
    rw [evaluateDirectImageSection_map, evaluateDirectImageSection_map] at h
    exact Subtype.ext h
  have hsheaf : ∀ F : Sheaf J (Type w), Presieve.IsSheafFor F.obj S.arrows := fun F =>
    (isSheaf_iff_isSheaf_of_type _ _).1 F.property S hS
  choose x hx using hlocal
  have hcompat : Presieve.FamilyOfElements.Compatible (P := (g.R.obj H).obj) (R := S.arrows) x := by
    intro Y₁ Y₂ Z k₁ k₂ f₁ f₂ h₁ h₂ hk
    apply hinj
    rw [NatTrans.naturality_apply (g.R.map ι).hom k₁.op,
      NatTrans.naturality_apply (g.R.map ι).hom k₂.op, hx f₁ h₁, hx f₂ h₂,
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp, hk]
  obtain ⟨y, hy, -⟩ := hsheaf (g.R.obj H) x hcompat
  have huy : (g.R.map ι).hom.app (op V) y = univ := by
    refine (hsheaf (g.R.obj (G.obj V))).isSeparatedFor.ext fun V' a ha => ?_
    rw [← NatTrans.naturality_apply (g.R.map ι).hom a.op, hy a ha, hx a ha]
  have hmem : p ∈ (B.sheafify K).obj (op U) := by
    have h : ι.hom.app (op U) (evaluateDirectImageSection g p y) = p := by
      rw [← evaluateDirectImageSection_map, huy, huniv]
    exact h ▸ (evaluateDirectImageSection g p y).2
  exact ⟨B.sieveOfSection p, hmem, fun U' f hf => hf⟩

/-- The inverse image of representables along a geometric morphism takes a binary product to a
product on sections. -/
@[blueprint "dm_relative_derivation_descent_tools.pair"]
theorem inverseImage_representable_prod {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) (V₁ V₂ : C) [HasBinaryProduct V₁ V₂] {U : D}
    (p₁ : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V₁))).obj.obj (op U))
    (p₂ : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V₂))).obj.obj (op U)) :
    ∃ q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (V₁ ⨯ V₂)))).obj.obj (op U),
      (g.L.map ((presheafToSheaf J (Type w)).map
          (yoneda.map (prod.fst : V₁ ⨯ V₂ ⟶ V₁)))).hom.app (op U) q = p₁ ∧
      (g.L.map ((presheafToSheaf J (Type w)).map
          (yoneda.map (prod.snd : V₁ ⨯ V₂ ⟶ V₂)))).hom.app (op U) q = p₂ := by
  have : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  let G : C ⥤ Type w := yoneda ⋙ presheafToSheaf J (Type w) ⋙ g.L ⋙
    sheafToPresheaf K (Type w) ⋙ (evaluation Dᵒᵖ (Type w)).obj (op U)
  have : PreservesLimit (pair V₁ V₂) G := by
    dsimp only [G]
    infer_instance
  let e := PreservesLimitPair.iso G V₁ V₂ ≪≫ Types.binaryProductIso (G.obj V₁) (G.obj V₂)
  let q₁ : G.obj V₁ := p₁
  let q₂ : G.obj V₂ := p₂
  let z : G.obj V₁ × G.obj V₂ := Prod.mk q₁ q₂
  refine ⟨ConcreteCategory.hom e.inv z, ?_, ?_⟩
  · have h : e.inv ≫ G.map (prod.fst : V₁ ⨯ V₂ ⟶ V₁) = TypeCat.ofHom Prod.fst := by
      rw [Iso.inv_comp_eq]
      simp only [e, Iso.trans_hom, PreservesLimitPair.iso_hom, Category.assoc,
        Types.binaryProductIso_hom_comp_fst, prodComparison_fst]
    exact ConcreteCategory.congr_hom h z
  · have h : e.inv ≫ G.map (prod.snd : V₁ ⨯ V₂ ⟶ V₂) = TypeCat.ofHom Prod.snd := by
      rw [Iso.inv_comp_eq]
      simp only [e, Iso.trans_hom, PreservesLimitPair.iso_hom, Category.assoc,
        Types.binaryProductIso_hom_comp_snd, prodComparison_snd]
    exact ConcreteCategory.congr_hom h z

end HodgeAtoms.Stack
