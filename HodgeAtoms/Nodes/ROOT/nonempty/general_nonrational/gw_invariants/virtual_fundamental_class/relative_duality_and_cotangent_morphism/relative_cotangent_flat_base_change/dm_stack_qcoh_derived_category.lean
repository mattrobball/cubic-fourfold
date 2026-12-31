module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.presheaf_strong_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition_public.BaseHomProperty
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# The small étale site of a Deligne–Mumford stack and `D_qc`

For a pseudofunctor `X` over `Sch_ℂ` we construct the small étale site `X_et`: objects are
pairs `(V, v)` of an algebraic space `V` and a representable étale `v : V → X`; a morphism
`(V', v') → (V, v)` is a map `φ : V' → V` with an invertible modification `α : v' ⇒ v ∘ φ`;
coverings are the families whose underlying maps are étale and jointly surjective on points.
The structure sheaf is `(V, v) ↦ Γ(V, O_V)`, and `D_qc(X)` is the full subcategory of the
derived category of `O_X`-modules with quasi-coherent cohomology sheaves.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open scoped Bicategory ZeroObject

namespace HodgeAtoms.DMStackDerived

attribute [local instance] CategoryTheory.uliftCategory

open HodgeAtoms.SmoothArtin

/-- A Deligne--Mumford stack over `ℂ`: an Artin stack with a representable
étale, surjective atlas from a scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.dm_stack"]
def IsDeligneMumfordStack (X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) : Prop :=
  IsArtinStack X ∧
    ∃ (U : Over (Spec (CommRingCat.of ℂ))) (p : (schemePseudofunctor U).StrongTrans X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p


/-- A morphism `φ : V' ⟶ V` of algebraic spaces is étale: `h_φ` is representable by algebraic
spaces whose projections are étale on an étale presentation, exactly as smoothness is defined
in `smooth_artin_stack_definition`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.etale_space_hom"]
def IsEtaleSpaceHom {V' V : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type} (φ : V' ⟶ V) : Prop :=
  IsRepresentableWith (HoldsViaSome @Etale) (presheafStrongTrans φ)

/-- An object of `X_et` is a pair `(V, v)` where `V` is an algebraic space over `ℂ` and
`v : h_V ⟶ X` is a strong transformation from its discrete pseudofunctor, representable by
algebraic spaces with étale projections on an étale presentation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.algebraic_space_etale_object"]
structure AlgebraicSpaceEtaleObject (X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) where
  V : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type
  isAlgebraicSpace : IsAlgebraicSpace V
  v : (presheafPseudofunctor V).StrongTrans X
  isEtale : IsRepresentableWith (HoldsViaSome @Etale) v

/-- A morphism `(V', v') → (V, v)` of `X_et`: a morphism `φ : V' → V` of algebraic spaces and
an invertible modification `α : v' ⇒ v ∘ φ`, given by its components
`α_{T,x} : v'(x) ≅ v(φ x)` in `X(T)` for `x ∈ V'(T)`, compatible with the naturality
isomorphisms of `v'` and `v` along every `u : T ⟶ T'`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.etale_site_hom"]
structure EtaleSiteHom {X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}} (U V : AlgebraicSpaceEtaleObject X) where
  φ : U.V ⟶ V.V
  α : ∀ (T : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ) (x : U.V.obj T),
    (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅ (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.app T x)))
  α_naturality : ∀ {T T' : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ} (u : T ⟶ T') (x : U.V.obj T),
    (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (X.map u.toLoc).toFunctor.map (α T x).hom =
      (α T' (U.V.map u x)).hom ≫
        (V.v.app ⟨T'⟩).toFunctor.map
          (⟨by exact NatTrans.naturality_apply φ u x⟩ :
            (ULift.up (Discrete.mk (φ.app T' (U.V.map u x)))) ⟶ (ULift.up (Discrete.mk (V.V.map u (φ.app T x))))) ≫
        (V.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.app T x)))

/-- The category `X_et`: identities are `(id, id)`, and `(ψ, β) ∘ (φ, α) = (ψ ∘ φ, βφ ∘ α)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.etale_site_category"]
instance etaleSiteCategory (X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) : Category.{1} (AlgebraicSpaceEtaleObject X) where
  Hom := EtaleSiteHom
  id U :=
    { φ := 𝟙 U.V
      α := fun _ _ => Iso.refl _
      α_naturality := fun {_ T'} u x => by
        have e : ∀ (a : U.V.obj T') (p : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
            (U.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
          fun _ _ => CategoryTheory.Functor.map_id _ _
        rw [e]
        simp only [Iso.refl_hom]
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
          Category.id_comp]
        rfl }
  comp {U V W} f g :=
    { φ := f.φ ≫ g.φ
      α := fun T x => f.α T x ≪≫ g.α T (f.φ.app T x)
      α_naturality := fun {T T'} u x => by
        have e : ∀ (a : V.V.obj T') (p : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
            (V.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
          fun _ _ => CategoryTheory.Functor.map_id _ _
        have e' : ∀ (a : W.V.obj T') (p : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
            (W.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
          fun _ _ => CategoryTheory.Functor.map_id _ _
        have key : ∀ (a b : V.V.obj T') (h : a = b),
            (V.v.app ⟨T'⟩).toFunctor.map (⟨h⟩ : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk b))) ≫ (g.α T' b).hom =
              (g.α T' a).hom ≫ (W.v.app ⟨T'⟩).toFunctor.map
                (⟨by subst h; rfl⟩ : (ULift.up (Discrete.mk (g.φ.app T' a))) ⟶ (ULift.up (Discrete.mk (g.φ.app T' b)))) := by
          rintro a b rfl
          rw [e, e']
          simp
        simp only [Iso.trans_hom, Functor.map_comp]
        erw [reassoc_of% (f.α_naturality u x), Category.assoc, Category.assoc,
          g.α_naturality u (f.φ.app T x)]
        erw [Category.assoc]
        congr 1
        erw [reassoc_of% (key _ _ _), ← Functor.map_comp_assoc]
        rfl }
  id_comp f := by
    rcases f with ⟨φ, α, hα⟩
    show EtaleSiteHom.mk _ _ _ = EtaleSiteHom.mk _ _ _
    congr 1
    funext T x
    exact Iso.refl_trans _
  comp_id f := by
    rcases f with ⟨φ, α, hα⟩
    show EtaleSiteHom.mk _ _ _ = EtaleSiteHom.mk _ _ _
    congr 1
    funext T x
    exact Iso.trans_refl _
  assoc f g h := by
    rcases f with ⟨φ₁, α₁, h₁⟩
    rcases g with ⟨φ₂, α₂, h₂⟩
    rcases h with ⟨φ₃, α₃, h₃⟩
    show EtaleSiteHom.mk _ _ _ = EtaleSiteHom.mk _ _ _
    congr 1
    funext T x
    exact Iso.trans_assoc _ _ _


/-- The étale coverings of `X_et`: a presieve on `(V, v)` is covering when the underlying
morphism of algebraic spaces of each of its arrows is étale and the arrows are jointly
surjective on points. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.etale_covering_family"]
def etalePrecoverage (X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) : Precoverage (AlgebraicSpaceEtaleObject X) where
  coverings U := {R | (∀ ⦃W : AlgebraicSpaceEtaleObject X⦄ (f : W ⟶ U), R f →
      IsEtaleSpaceHom (EtaleSiteHom.φ f)) ∧
    ∀ x : Points U.V, ∃ (W : AlgebraicSpaceEtaleObject X) (f : W ⟶ U), R f ∧
      ∃ y : Points W.V, Points.map (EtaleSiteHom.φ f) y = x}

/-- The étale topology of `X_et`: the Grothendieck topology generated by the étale
coverings. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.etale_topology"]
def etaleTopology (X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) : GrothendieckTopology (AlgebraicSpaceEtaleObject X) :=
  (etalePrecoverage X).toGrothendieck

/-- The ring `Γ(V, O_V)` of global functions of a presheaf `V` on `Sch_ℂ`: morphisms of
presheaves `V ⟶ O` to `O : T ↦ Γ(T, O_T)`, that is families `s_T : V(T) → Γ(T, O_T)`
compatible with pullback, as a subring of the product ring. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.global_functions"]
def globalFunctions (V : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type) :
    Subring (∀ T : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ, V.obj T → ((Over.forget _).op ⋙ Scheme.Γ).obj T) where
  carrier := {s | ∀ ⦃T T' : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ⦄ (u : T ⟶ T') (x : V.obj T),
    ((Over.forget _).op ⋙ Scheme.Γ).map u (s T x) = s T' (V.map u x)}
  mul_mem' {a b} ha hb T T' u x := by
    simp only [Pi.mul_apply, map_mul]
    rw [ha u x, hb u x]
  one_mem' T T' u x := by simp only [Pi.one_apply, map_one]
  add_mem' {a b} ha hb T T' u x := by
    simp only [Pi.add_apply, map_add]
    rw [ha u x, hb u x]
  zero_mem' T T' u x := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {a} ha T T' u x := by
    simp only [Pi.neg_apply, map_neg]
    rw [ha u x]

/-- Pullback of global functions along a morphism of presheaves `φ : V' ⟶ V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.global_functions_map"]
def globalFunctionsMap {V' V : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type} (φ : V' ⟶ V) :
    globalFunctions V →+* globalFunctions V' where
  toFun s := ⟨fun T x => s.1 T (φ.app T x), fun T T' u x =>
    (s.2 u (φ.app T x)).trans (congrArg (s.1 T') (NatTrans.naturality_apply φ u x).symm)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of rings `(V, v) ↦ Γ(V, O_V)` on `X_et`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.structure_presheaf"]
def structurePresheaf (X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) : (AlgebraicSpaceEtaleObject X)ᵒᵖ ⥤ CommRingCat.{1} where
  obj U := CommRingCat.of (globalFunctions U.unop.V)
  map f := CommRingCat.ofHom (globalFunctionsMap (EtaleSiteHom.φ f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl


/-- The structure sheaf `O_X` of `X_et`: the sheaf of rings associated with
`(V, v) ↦ Γ(V, O_V)` (which is already a sheaf, `structurePresheaf_isSheaf`). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.structure_sheaf"]
def structureSheaf (X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) : Sheaf (etaleTopology X) RingCat.{1} :=
  (presheafToSheaf (etaleTopology X) RingCat.{1}).obj
    (structurePresheaf X ⋙ forget₂ CommRingCat RingCat)

/-- An object `(V, v)` of `X_et` is affine when `V` is represented by an affine scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.affine_etale_object"]
def IsAffineEtaleObject {X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}} (U : AlgebraicSpaceEtaleObject X) : Prop :=
  ∃ A : Over (Spec (CommRingCat.of ℂ)), IsAffine A.left ∧ Nonempty (U.V ≅ yoneda.obj A)

attribute [local instance] HasExt.standard


attribute [local instance] HasDerivedCategory.standard

/-- `D_qc(X)`: the objects `K` of `D(O_X) = D(Mod(O_X))` all of whose cohomology sheaves
`H^i(K)`, `i ∈ ℤ`, are quasi-coherent. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.qc_derived_subcategory"]
def qcDerivedSubcategory (X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    ObjectProperty (DerivedCategory (SheafOfModules.{1} (structureSheaf X))) :=
  fun K => ∀ i : ℤ, (SheafOfModules.isQuasicoherent (structureSheaf X))
    ((HomologicalComplexUpToQuasiIso.homologyFunctor
      (C := SheafOfModules.{1} (structureSheaf X)) (c := ComplexShape.up ℤ) i).obj K)


/-- The three object properties `D_qc(X)`, `D^{≤n}_qc(X)` and `D^{≥n}_qc(X)` of `D(O_X)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.derived_category_data"]
structure QcohDerivedCategoryData (X : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}) where
  D_qc : ObjectProperty (DerivedCategory (SheafOfModules.{1} (structureSheaf X)))
  D_le : ℤ → ObjectProperty (DerivedCategory (SheafOfModules.{1} (structureSheaf X)))
  D_ge : ℤ → ObjectProperty (DerivedCategory (SheafOfModules.{1} (structureSheaf X)))


end HodgeAtoms.DMStackDerived
