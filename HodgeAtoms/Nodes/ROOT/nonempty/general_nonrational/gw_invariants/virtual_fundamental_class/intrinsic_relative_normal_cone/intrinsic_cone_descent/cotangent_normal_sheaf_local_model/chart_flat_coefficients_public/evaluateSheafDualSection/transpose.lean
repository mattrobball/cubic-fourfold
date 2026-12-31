module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

/-!
# Evaluation of the dual of a map adjoint to a map into a direct image
-/

public section

set_option autoImplicit false

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w u

/-- Evaluation of the negative of a dual section. -/
private theorem evaluateSheafDualSection_neg {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {M : SheafOfModules.{w} (ringCatSheaf R)} {W : C} (s : M.val.obj (op W))
    (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R M W s (-x) = -evaluateSheafDualSection R M W s x :=
  (AddMonoidHom.mk' (fun y => evaluateSheafDualSection R M W s y)
    (evaluateSheafDualSection_add s)).map_neg x

/-- The value of minus the dual of a map `g` at a section `s` is minus the value at `g s`. -/
theorem evaluateSheafDualSection_neg_map {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {M N : SheafOfModules.{w} (ringCatSheaf R)} (g : N ⟶ M) {W : C}
    (s : N.val.obj (op W)) (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R N W s
        ((-(MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).map g.op).val.app
          (op W) x) =
      -evaluateSheafDualSection R M W (g.val.app (op W) s) x := by
  refine (evaluateSheafDualSection_neg s
    (((pre g).app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).val.app (op W) x)).trans ?_
  exact congrArg Neg.neg (evaluateSheafDualSection_pre g s x)

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}

/-- The adjoint of the map adjoint to `f` is `f`. -/
private theorem homEquiv_of_counit {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B} {G : B ⥤ A}
    (adj : F ⊣ G) (ε : G ⋙ F ⟶ 𝟭 B) (hε : adj.counit = ε) {N : A} {M : B} (f : N ⟶ G.obj M) :
    adj.homEquiv N M (F.map f ≫ ε.app M) = f := by
  subst hε
  rw [← adj.homEquiv_counit]
  exact Equiv.apply_symm_apply _ _

/-- The counit of the adjunction between module pullback and module direct image. -/
private theorem moduleAdjunction_counit (φ : RingedToposMorphism R S) :
    (modulePullbackDirectImageAdjunction R S φ).counit = modulePullbackDirectImageCounit R S φ :=
  rfl

/-- The adjoint of the map of modules adjoint to `f` is `f`. -/
private theorem homEquiv_map_comp_counit (φ : RingedToposMorphism R S)
    {N : SheafOfModules.{u + 1} (ringCatSheaf R)} {M : SheafOfModules.{u + 1} (ringCatSheaf S)}
    (f : N ⟶ (moduleDirectImage φ).obj M) :
    (modulePullbackDirectImageAdjunction R S φ).homEquiv N M ((modulePullback R S φ).map f ≫
      (modulePullbackDirectImageCounit R S φ).app M) = f :=
  homEquiv_of_counit _ _ (moduleAdjunction_counit φ) f

/-- A map whose adjoint is `f` sends the value at a point of the pullback of a section `s` to the value at that
point of the section `f s` of the direct image. -/
private theorem pointValue_of_homEquiv (φ : RingedToposMorphism R S)
    {N : SheafOfModules.{u + 1} (ringCatSheaf R)} {M : SheafOfModules.{u + 1} (ringCatSheaf S)}
    (α : (modulePullback R S φ).obj N ⟶ M) (f : N ⟶ (moduleDirectImage φ).obj M)
    (h : (modulePullbackDirectImageAdjunction R S φ).homEquiv N M α = f) {V : C} {W : D}
    (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (s : N.val.obj (op V)) :
    (α.val.app (op W)).hom (modulePullbackPointValue φ N q s) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M)
        φ.geometric q ((f.val.app (op V)).hom s) := by
  subst h
  exact (evaluateDirectImageSection_homEquiv φ N M α q s).symm

/-- The map adjoint to `f : N ⟶ φ_* M` sends the value at a point `q` of the pullback of a section `s` of
`N` to the value at `q` of the section `f s` of the direct image. -/
theorem transpose_pointValue (φ : RingedToposMorphism R S) {N : SheafOfModules.{u + 1} (ringCatSheaf R)}
    {M : SheafOfModules.{u + 1} (ringCatSheaf S)} (f : N ⟶ (moduleDirectImage φ).obj M) {V : C} {W : D}
    (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (s : N.val.obj (op V)) :
    (((modulePullback R S φ).map f ≫ (modulePullbackDirectImageCounit R S φ).app M).val.app (op W)).hom
        (modulePullbackPointValue φ N q s) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M)
        φ.geometric q ((f.val.app (op V)).hom s) :=
  pointValue_of_homEquiv φ _ f (homEquiv_map_comp_counit φ f) q s

/-- The value of minus the dual of the map adjoint to `f : N ⟶ φ_* M` at the pullback of a section `s` of `N`
is minus the value at the section `f s` of the direct image, read at the same point. -/
theorem evaluateSheafDualSection_neg_transpose [HasWeakSheafify J AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (φ : RingedToposMorphism R S) {N : SheafOfModules.{u + 1} (ringCatSheaf R)}
    {M : SheafOfModules.{u + 1} (ringCatSheaf S)} (f : N ⟶ (moduleDirectImage φ).obj M) {V : C} {W : D}
    (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (s : N.val.obj (op V)) (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection S ((modulePullback R S φ).obj N) W (modulePullbackPointValue φ N q s)
        ((-(MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S)))).map
          ((modulePullback R S φ).map f ≫ (modulePullbackDirectImageCounit R S φ).app M).op).val.app
            (op W) x) =
      -evaluateSheafDualSection S M W (evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})).obj M)
        φ.geometric q ((f.val.app (op V)).hom s)) x := by
  refine (evaluateSheafDualSection_neg_map _ _ x).trans ?_
  exact congrArg (fun m => -evaluateSheafDualSection S M W m x) (transpose_pointValue φ f q s)

end HodgeAtoms.Stack
