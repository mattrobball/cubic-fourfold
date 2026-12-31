module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Types.Products

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- A section of the inverse image of a sheafified representable lifts, locally, along the
arrows of any covering sieve of the represented object. -/
@[blueprint "qc_inverse_image_point_lift"]
theorem inverseImage_point_locally_lifts (g : GeometricMorphism J K) {V : C} (S : Sieve V)
    (hS : S ∈ J V) {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    ∃ T ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f → ∃ (V' : C) (v : V' ⟶ V), S v ∧
      ∃ p' : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U'),
        (g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U') p' =
          (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p := by
  let a := presheafToSheaf J (Type w)
  let G := g.L.obj (a.obj (yoneda.obj V))
  let G0 : Subfunctor G.obj :=
    { obj := fun X => {y | ∃ (V' : C) (v : V' ⟶ V), S v ∧
        ∃ p' : (g.L.obj (a.obj (yoneda.obj V'))).obj.obj X,
          (g.L.map (a.map (yoneda.map v))).hom.app X p' = y}
      map := by
        rintro X Y f y ⟨V', v, hv, p', rfl⟩
        exact ⟨V', v, hv, (g.L.obj (a.obj (yoneda.obj V'))).obj.map f p',
          NatTrans.naturality_apply (g.L.map (a.map (yoneda.map v))).hom f p'⟩ }
  let H := G0.sheafify K
  have hH : Presheaf.IsSheaf K H.toFunctor :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      (Subfunctor.sheafify_isSheaf G0 ((isSheaf_iff_isSheaf_of_type _ _).1 G.property))
  let HS : Sheaf K (Type w) := ⟨H.toFunctor, hH⟩
  let ι : HS ⟶ G := ⟨H.ι⟩
  have : Mono ι := Sheaf.Hom.mono_of_presheaf_mono K (Type w) ι (h := inferInstanceAs (Mono H.ι))
  suffices hp : p ∈ H.obj (op U) by
    exact ⟨G0.sieveOfSection p, hp, fun U' f hf => hf⟩
  let E : ∀ (W : C) (F : Sheaf K (Type w)),
      (g.L.obj (a.obj (yoneda.obj W)) ⟶ F) ≃ (g.R.obj F).obj.obj (op W) := fun W F =>
    ((g.adj.homEquiv _ _).trans ((sheafificationAdjunction J (Type w)).homEquiv _ _)).trans
      yonedaEquiv
  have E_comp : ∀ (W : C) (F F' : Sheaf K (Type w)) (l : g.L.obj (a.obj (yoneda.obj W)) ⟶ F)
      (m : F ⟶ F'), E W F' (l ≫ m) = (g.R.map m).hom.app (op W) (E W F l) := by
    intro W F F' l m
    simp only [E, Equiv.trans_apply]
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
    exact yonedaEquiv_comp _ _
  have E_res : ∀ {W W' : C} (v : W' ⟶ W) (F : Sheaf K (Type w))
      (l : g.L.obj (a.obj (yoneda.obj W)) ⟶ F),
      E W' F (g.L.map (a.map (yoneda.map v)) ≫ l) = (g.R.obj F).obj.map v.op (E W F l) := by
    intro W W' v F l
    simp only [E, Equiv.trans_apply]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
    exact (yonedaEquiv_naturality _ v).symm
  let lam : ∀ ⦃V' : C⦄ (v : V' ⟶ V), S v → (g.L.obj (a.obj (yoneda.obj V')) ⟶ HS) :=
    fun V' v hv => ⟨Subfunctor.lift (g.L.map (a.map (yoneda.map v))).hom (G := H) (by
      intro X y hy
      obtain ⟨p', rfl⟩ := hy
      exact Subfunctor.le_sheafify K G0 X ⟨V', v, hv, p', rfl⟩)⟩
  have hlam : ∀ ⦃V' : C⦄ (v : V' ⟶ V) (hv : S v), lam v hv ≫ ι = g.L.map (a.map (yoneda.map v)) :=
    fun V' v hv => by
      apply Sheaf.hom_ext
      rfl
  let x : Presieve.FamilyOfElements (g.R.obj HS).obj (S : Presieve V) :=
    fun V' v hv => E V' HS (lam v hv)
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V' V'' v w hv
    show E V'' HS (lam (w ≫ v) (S.downward_closed hv w)) = (g.R.obj HS).obj.map w.op (E V' HS (lam v hv))
    rw [← E_res]
    congr 1
    rw [← cancel_mono ι, Category.assoc, hlam (w ≫ v) (S.downward_closed hv w), hlam v hv,
      ← g.L.map_comp, ← a.map_comp, ← yoneda.map_comp]
  have hR : Presieve.IsSheaf J (g.R.obj HS).obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (g.R.obj HS).property
  have hRG : Presieve.IsSheaf J (g.R.obj G).obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (g.R.obj G).property
  obtain ⟨y, hy, -⟩ := hR S hS x hx
  have hglue : (g.R.map ι).hom.app (op V) y = E V G (𝟙 G) := by
    refine (hRG S hS).isSeparatedFor.ext fun V' v hv => ?_
    refine (NatTrans.naturality_apply (g.R.map ι).hom v.op y).symm.trans ?_
    rw [hy v hv, ← E_res, Category.comp_id]
    show (g.R.map ι).hom.app (op V') (E V' HS (lam v hv)) = _
    rw [← E_comp, hlam v hv]
  have hsec : (E V HS).symm y ≫ ι = 𝟙 G := by
    apply (E V G).injective
    rw [E_comp, Equiv.apply_symm_apply]
    exact hglue
  have h2 : ι.hom.app (op U) (((E V HS).symm y).hom.app (op U) p) = p :=
    congrArg (fun m : G ⟶ G => m.hom.app (op U) p) hsec
  exact Eq.subst (motive := fun q => q ∈ H.obj (op U)) h2
    (((E V HS).symm y).hom.app (op U) p).property

/-- Two sections of inverse images of sheafified representables come from one section of the
inverse image of the sheafified representable of the product. -/
@[blueprint "qc_inverse_image_point_pair"]
theorem inverseImage_point_pair (g : GeometricMorphism J K) [HasBinaryProducts C] {V₁ V₂ : C}
    {U : D}
    (p₁ : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V₁))).obj.obj (op U))
    (p₂ : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V₂))).obj.obj (op U)) :
    ∃ p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (V₁ ⨯ V₂)))).obj.obj (op U),
      (g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map prod.fst))).hom.app (op U) p = p₁ ∧
      (g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map prod.snd))).hom.app (op U) p = p₂ := by
  have := g.preservesFiniteLimits
  let Φ : C ⥤ Type w := yoneda ⋙ presheafToSheaf J (Type w) ⋙ g.L ⋙ sheafToPresheaf K (Type w) ⋙
    (evaluation Dᵒᵖ (Type w)).obj (op U)
  have h : IsLimit (BinaryFan.mk (Φ.map (prod.fst : V₁ ⨯ V₂ ⟶ V₁)) (Φ.map prod.snd)) :=
    mapIsLimitOfPreservesOfIsLimit Φ prod.fst prod.snd (prodIsProd V₁ V₂)
  obtain ⟨l, h1, h2⟩ := BinaryFan.IsLimit.lift' h
    (TypeCat.ofHom (fun _ : PUnit.{w + 1} => p₁)) (TypeCat.ofHom (fun _ : PUnit.{w + 1} => p₂))
  exact ⟨l PUnit.unit, ConcreteCategory.congr_hom h1 PUnit.unit,
    ConcreteCategory.congr_hom h2 PUnit.unit⟩

end HodgeAtoms.Stack
