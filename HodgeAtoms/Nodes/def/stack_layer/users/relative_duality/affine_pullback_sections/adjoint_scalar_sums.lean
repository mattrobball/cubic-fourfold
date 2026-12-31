module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.direct_image_adjoint_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.tensor_unit_action

/-!
# Sums of adjoints of scalar multiplications

Let `φ` be a morphism of ringed topoi and `τ i` functions on its source. The maps
`M ⟶ φ_* φ^* M` adjoint to multiplication by `τ i` exhibit the sections of `φ_* φ^* M` over `W` as
the finite sums of sections of `M` over `W` as soon as the sections of `φ^* M` over `U` are the
finite sums of the products `τ i • φ^* x`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Two left adjoints of the same functor differ by an isomorphism that matches the adjunction
bijections. -/
private theorem exists_iso_homEquiv_eq {A B : Type*} [Category* A] [Category* B]
    {L L' : A ⥤ B} {R : B ⥤ A} (a : L ⊣ R) (a' : L' ⊣ R) :
    ∃ θ : L' ≅ L, ∀ (M : A) (N : B) (k : L.obj M ⟶ N),
      a.homEquiv M N k = a'.homEquiv M N (θ.hom.app M ≫ k) := by
  refine ⟨a'.leftAdjointUniq a, fun M N k => ?_⟩
  rw [a.homEquiv_unit, a'.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ R.map k) (Adjunction.unit_leftAdjointUniq_hom_app a' a M).symm

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}

/-- The value at a section `x` of the adjoint of multiplication by `t`, evaluated at a point `p`,
is `t` times the image of `x` in the chosen pullback. -/
private theorem exists_evaluation_scalar_adjoint (φ : RingedToposMorphism R S)
    {L : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S)}
    (a : L ⊣ moduleDirectImage φ) {W : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj (op U))
    (hev : ∀ F : Sheaf K (Type (u + 1)),
      Function.Bijective (evaluateDirectImageSection (F := F) φ.geometric p))
    (M : SheafOfModules.{u + 1} (ringCatSheaf R)) :
    ∃ (ev : ((moduleDirectImage φ).obj (L.obj M)).val.obj (op W) ≃+ (L.obj M).val.obj (op U))
      (θ : (modulePullback R S φ).obj M ≅ L.obj M),
      ∀ (τ : 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S)) ⟶
          𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S))) (x : M.val.obj (op W)),
        ev ((a.homEquiv M (L.obj M)
          ((λ_ (L.obj M)).inv ≫ (τ ▷ L.obj M) ≫ (λ_ (L.obj M)).hom)).val.app (op W) x) =
        (θ.hom.val.app (op U)).hom ((show (ringCatSheaf S).obj.obj (op U) from
          τ.val.app (op U) (show (ringCatSheaf S).obj.obj (op U) from 1)) •
            modulePullbackPointValue φ M p x) := by
  obtain ⟨θ, hθ⟩ := exists_iso_homEquiv_eq a (modulePullbackDirectImageAdjunction R S φ)
  obtain ⟨ev, hE⟩ := exists_directImage_pointEvaluation φ (L.obj M) p hev
  refine ⟨ev, θ.app M, fun τ x => ?_⟩
  rw [hθ, hE]
  refine (unitEndomorphism_tensor_app (L.obj M) τ (op U) _).trans ?_
  exact (map_smul ((θ.hom.app M).val.app (op U)).hom _ _).symm

/-- Let `φ` be a morphism of ringed topoi, `L` any left adjoint of the direct image of modules,
`p` a section over `U` of the inverse image of the sheaf represented by `W` at which every sheaf
evaluates bijectively, and `τ i` a family of endomorphisms of the structure sheaf of the source.
If every section over `U` of the pullback of `M` is a unique finite sum of products of `τ i 1`
with pulled back sections `x i` of `M` over `W`, then every section over `W` of the direct image of
`L M` is a unique finite sum of values at `x i` of the adjoints of multiplication by `τ i`. -/
@[blueprint "adjoint_scalar_sum_bijective"]
theorem adjoint_scalar_sum_bijective (φ : RingedToposMorphism R S)
    {L : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S)}
    (a : L ⊣ moduleDirectImage φ) {W : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj (op U))
    (hev : ∀ F : Sheaf K (Type (u + 1)),
      Function.Bijective (evaluateDirectImageSection (F := F) φ.geometric p))
    (M : SheafOfModules.{u + 1} (ringCatSheaf R)) {I : Type (u + 1)}
    (τ : I → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S)) ⟶
      𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S))))
    (hM : Function.Bijective (fun m : I →₀ M.val.obj (op W) => m.sum fun i x =>
      (show (ringCatSheaf S).obj.obj (op U) from
        (τ i).val.app (op U) (show (ringCatSheaf S).obj.obj (op U) from 1)) •
          modulePullbackPointValue φ M p x)) :
    Function.Bijective (fun m : I →₀ M.val.obj (op W) => m.sum fun i x =>
      (a.homEquiv M (L.obj M)
        ((λ_ (L.obj M)).inv ≫ (τ i ▷ L.obj M) ≫ (λ_ (L.obj M)).hom)).val.app (op W) x) := by
  obtain ⟨ev, θ, h⟩ := exists_evaluation_scalar_adjoint φ a p hev M
  have hθ : Function.Bijective (θ.hom.val.app (op U)).hom :=
    ((SheafOfModules.evaluation (ringCatSheaf S) (op U)).mapIso θ).toLinearEquiv.bijective
  refine (ev.bijective.of_comp_iff' _).mp ?_
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp (hθ.comp hM)
  refine (map_finsuppSum (θ.hom.val.app (op U)).hom m _).trans ?_
  refine Eq.trans ?_ (map_finsuppSum ev m _).symm
  exact Finsupp.sum_congr fun i _ => (h (τ i) (m i)).symm

end HodgeAtoms.Stack
