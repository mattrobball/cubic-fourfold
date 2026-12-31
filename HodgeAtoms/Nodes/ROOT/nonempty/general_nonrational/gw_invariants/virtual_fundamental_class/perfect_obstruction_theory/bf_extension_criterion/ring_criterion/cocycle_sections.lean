module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.generator_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.polynomial_stage_faces

/-!
# The cocycle of a null-homotopy, on sections

Let `γ` be a map from the degree one part of the cotangent complex of `φ' : A' ⟶ B'` to a sheaf of
modules `M`, killing boundaries, and let `H` be a map from the degree zero part of the cotangent
complex of `φ : A ⟶ B` to the direct image of `M` along a morphism of ringed topoi. On polynomial
sections `γ` and `H` give functions `cocycleValue` and `homotopyValue`; this file lists the
equations they satisfy.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CocycleSections

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}

set_option quotPrecheck false in
local notation:max "Poly" φ:arg n:arg =>
  Functor.obj (presheafCotangentAugmentedStages (Sheaf.homEquiv φ)) (op (SimplexCategory.mk n))
section Value

variable {φ' : A' ⟶ B'} {M N : SheafOfModules.{w} (ringCatSheaf B')}

/-- The value of a map out of the degree one part of the cotangent complex on the differential of a
polynomial section. -/
noncomputable def cocycleValue (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (U : D) (u : (Poly φ' 1).left.right.obj (op U)) :
    M.val.obj (op U) :=
  γ.val.app (op U) (cotangentSheafGenerator φ' 1 U u)

theorem cocycleValue_eq (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (U : D) (u : (Poly φ' 1).left.right.obj (op U)) :
    cocycleValue γ U u = γ.val.app (op U) (cotangentSheafGenerator φ' 1 U u) := by
  rfl

theorem cocycleValue_add (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (U : D)
    (u v : (Poly φ' 1).left.right.obj (op U)) :
    cocycleValue γ U (u + v) = cocycleValue γ U u + cocycleValue γ U v :=
  (congrArg (γ.val.app (op U)) (GeneratorSections.generator_add φ' 1 U u v)).trans (map_add _ _ _)

theorem cocycleValue_mul (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (U : D)
    (u v : (Poly φ' 1).left.right.obj (op U)) :
    cocycleValue γ U (u * v) =
      (show (ringCatSheaf B').obj.obj (op U) from (Poly φ' 1).hom.right.app (op U) u) •
          cocycleValue γ U v +
        (show (ringCatSheaf B').obj.obj (op U) from (Poly φ' 1).hom.right.app (op U) v) •
          cocycleValue γ U u :=
  (congrArg (γ.val.app (op U)) (GeneratorSections.generator_mul φ' 1 U u v)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)))

/-- A map killing the boundaries from degree two takes the value of a section at the difference of
its two faces. -/
theorem cocycleValue_boundary (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (hγ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 2 1 ≫ γ = 0) (U : D)
    (u : (Poly φ' 1).left.right.obj (op U)) :
    cocycleValue γ U u = cocycleValue γ U (MvPolynomial.X (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
          (SimplexCategory.δ (0 : Fin 2)).op).left.right.app (op U) u)) -
      cocycleValue γ U (MvPolynomial.X (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
          (SimplexCategory.δ (1 : Fin 2)).op).left.right.app (op U) u)) := by
  have h : γ.val.app (op U) ((((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 2 1).val.app (op U)
      (cotangentSheafGenerator φ' 2 U (MvPolynomial.X u))) = 0 :=
    congrArg (fun k => k.val.app (op U) (cotangentSheafGenerator φ' 2 U (MvPolynomial.X u))) hγ
  have e₀ := PolynomialStageFaces.δ_two_zero_X (Sheaf.homEquiv φ') (op U) u
  have e₁ := PolynomialStageFaces.δ_two_succ_X (Sheaf.homEquiv φ') 0 (op U) u
  have e₂ := PolynomialStageFaces.δ_two_succ_X (Sheaf.homEquiv φ') 1 (op U) u
  have b := (GeneratorSections.boundary_two φ' U (MvPolynomial.X u)).trans
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (cotangentSheafGenerator φ' 1 U) e₀)
      (congrArg (cotangentSheafGenerator φ' 1 U) e₁))
      (congrArg (cotangentSheafGenerator φ' 1 U) e₂))
  have h' := (congrArg (γ.val.app (op U)) b).symm.trans h
  have h'' := ((congrArg₂ (· + ·) (map_sub (γ.val.app (op U)).hom _ _) rfl).symm.trans
    (map_add (γ.val.app (op U)).hom _ _).symm).trans h'
  rw [sub_add] at h''
  exact sub_eq_zero.mp h''

theorem cocycleValue_restrict (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) {U U' : D} (f : U' ⟶ U)
    (u : (Poly φ' 1).left.right.obj (op U)) :
    cocycleValue γ U' ((Poly φ' 1).left.right.map f.op u) =
      M.val.map f.op (cocycleValue γ U u) :=
  (congrArg (γ.val.app (op U')) (GeneratorSections.generator_restrict φ' 1 f u)).symm.trans
    (PresheafOfModules.naturality_apply γ.val f.op _)

/-- The image of the value of `γ` under a map `d` with `γ ≫ d` a boundary. -/
theorem map_cocycleValue (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (d : M ⟶ N) (δ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 0 ⟶ N)
    (h : γ ≫ d = ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 1 0 ≫ δ) (U : D) (u : (Poly φ' 1).left.right.obj (op U)) :
    d.val.app (op U) (cocycleValue γ U u) =
      δ.val.app (op U) (cotangentSheafGenerator φ' 0 U (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
          (SimplexCategory.δ (0 : Fin 2)).op).left.right.app (op U) u)) -
        δ.val.app (op U) (cotangentSheafGenerator φ' 0 U (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
          (SimplexCategory.δ (1 : Fin 2)).op).left.right.app (op U) u)) := by
  have e : d.val.app (op U) (cocycleValue γ U u) =
      δ.val.app (op U) ((((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 1 0).val.app (op U) (cotangentSheafGenerator φ' 1 U u)) :=
    congrArg (fun k => k.val.app (op U) (cotangentSheafGenerator φ' 1 U u)) h
  exact e.trans ((congrArg (δ.val.app (op U)) (GeneratorSections.boundary_one φ' U u)).trans
    (map_sub (δ.val.app (op U)).hom _ _))

end Value

section Homotopy

variable {φ : A ⟶ B} {g : RingedToposMorphism B B'} {M N : SheafOfModules.{w} (ringCatSheaf B')}

/-- The value, at a generalized point, of a map from the degree zero part of the cotangent complex
to a direct image on the differential of a polynomial section. -/
noncomputable def homotopyValue (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M) {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (y : (Poly φ 0).left.right.obj (op V)) : M.val.obj (op U) :=
  evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p
    (H.val.app (op V) (cotangentSheafGenerator φ 0 V y))

theorem homotopyValue_add (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M) {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x y : (Poly φ 0).left.right.obj (op V)) :
    homotopyValue H p (x + y) = homotopyValue H p x + homotopyValue H p y :=
  (congrArg (evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p)
    ((congrArg (H.val.app (op V)) (GeneratorSections.generator_add φ 0 V x y)).trans
      (map_add _ _ _))).trans ((evaluateDirectImageSection_linear g M p).1 _ _)

theorem homotopyValue_mul (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M) {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x y : (Poly φ 0).left.right.obj (op V)) :
    homotopyValue H p (x * y) =
      (show (ringCatSheaf B').obj.obj (op U) from
        cotangentPulledBackRingSections g.geometric g.structureMap p
          ((Poly φ 0).hom.right.app (op V) x)) • homotopyValue H p y +
        (show (ringCatSheaf B').obj.obj (op U) from
          cotangentPulledBackRingSections g.geometric g.structureMap p
            ((Poly φ 0).hom.right.app (op V) y)) • homotopyValue H p x := by
  have hl := evaluateDirectImageSection_linear g M p
  refine (congrArg (evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p)
    ((congrArg (H.val.app (op V)) (GeneratorSections.generator_mul φ 0 V x y)).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))))).trans ?_
  exact (hl.1 _ _).trans (congrArg₂ (· + ·) (hl.2 _ _) (hl.2 _ _))

theorem homotopyValue_C (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M) {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (t : A.obj.obj (op V)) : homotopyValue H p (MvPolynomial.C t) = 0 := by
  have hl := (evaluateDirectImageSection_linear g M p).1 0 0
  rw [add_zero] at hl
  refine (congrArg (evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p)
    ((congrArg (H.val.app (op V)) (GeneratorSections.generator_C φ V t)).trans
      (map_zero _))).trans ?_
  have h₀ : ∀ z : M.val.obj (op U), z = z + z → z = 0 := fun z h => left_eq_add.mp h
  exact h₀ _ hl

theorem homotopyValue_restrict (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M) {V : C} {U U' : D}
    (f : U' ⟶ U) (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (y : (Poly φ 0).left.right.obj (op V)) :
    homotopyValue H (((g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U'))) y =
      M.val.map f.op (homotopyValue H p y) :=
  evaluateDirectImageSection_point_map g.geometric _ f p _

theorem homotopyValue_section (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M) {V V' : C} {U : D}
    (v : V' ⟶ V) (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U)) (y : (Poly φ 0).left.right.obj (op V)) :
    homotopyValue H p ((Poly φ 0).left.right.map v.op y) =
      homotopyValue H (((g.geometric.L.map
        ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U) p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))) y := by
  refine (congrArg (evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p)
    ((congrArg (H.val.app (op V')) (GeneratorSections.generator_restrict φ 0 v y)).symm.trans
      (PresheafOfModules.naturality_apply H.val v.op _))).trans ?_
  exact evaluateDirectImageSection_section_map g.geometric
    ((SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) v p _

end Homotopy

section Square

variable {φ : A ⟶ B} {φ' : A' ⟶ B'} {g : RingedToposMorphism B B'}
  {a : (ringedInverseImage g.geometric).obj A ⟶ A'}
  (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
  {M N : SheafOfModules.{w} (ringCatSheaf B')}

/-- The value of the simplicial cotangent map at a generalized point. -/
private theorem simplicialMap_value (n : ℕ) {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (x : (Poly φ n).left.right.obj (op V)) :
    evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj
          ((cotangentSimplicialModuleOfSheafMap.{w} φ').obj (op (SimplexCategory.mk n))))
      g.geometric p
      (((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk n))).val.app (op V) (cotangentSheafGenerator φ n V x)) =
      cotangentSheafGenerator φ' n U
        ((PresheafPolynomial.stageEquiv φ'.hom (op U) (n + 1)).symm
          (TauCeti.PolynomialResolution.map (cotangentPulledBackRingSections g.geometric a p)
            (cotangentPulledBackRingSections g.geometric g.structureMap p) (n + 1)
            (PresheafPolynomial.stageEquiv φ.hom (op V) (n + 1) x))) :=
  (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose_spec.1 n V U p x

/-- The map of polynomial stages of degree zero at a generalized point. -/
noncomputable def stageValue (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A') {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (y : (Poly φ 0).left.right.obj (op V)) : (Poly φ' 0).left.right.obj (op U) :=
  (PresheafPolynomial.stageEquiv φ'.hom (op U) 1).symm
    (TauCeti.PolynomialResolution.map (cotangentPulledBackRingSections g.geometric a p)
      (cotangentPulledBackRingSections g.geometric g.structureMap p) 1
      (PresheafPolynomial.stageEquiv φ.hom (op V) 1 y))

include comm in
/-- On a variable of the degree one stage, a map `γ` whose pullback is a boundary takes the
difference of the values of the homotopy. -/
theorem cocycleValue_stageValue (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M)
    (h : (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 1)) ≫ (moduleDirectImage g).map γ = ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)).d 1 0 ≫ H)
    {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (y : (Poly φ 0).left.right.obj (op V)) :
    cocycleValue γ U (MvPolynomial.X (stageValue φ φ' g a p y)) =
      homotopyValue H p y -
        homotopyValue H p (MvPolynomial.X ((Poly φ 0).hom.right.app (op V) y)) := by
  have e₀ := PolynomialStageFaces.δ_zero_X (Sheaf.homEquiv φ) (op V) y
  have e₁ := PolynomialStageFaces.δ_one_X (Sheaf.homEquiv φ) (op V) y
  have hb := (GeneratorSections.boundary_one φ V (MvPolynomial.X y)).trans
    (congrArg₂ (· - ·) (congrArg (cotangentSheafGenerator φ 0 V) e₀)
      (congrArg (cotangentSheafGenerator φ 0 V) e₁))
  have hs := (simplicialMap_value comm 1 p (MvPolynomial.X y)).trans
    (congrArg (cotangentSheafGenerator φ' 1 U)
      (PolynomialStageFaces.stage_map_succ_X φ.hom φ'.hom
        (cotangentPulledBackRingSections g.geometric a p)
        (cotangentPulledBackRingSections g.geometric g.structureMap p) y))
  have hn := congrArg (fun k => evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p
    (k.val.app (op V) (cotangentSheafGenerator φ 1 V (MvPolynomial.X y)))) h
  have hm := evaluateDirectImageSection_map g.geometric
    ((SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).map γ) p
    (((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 1))).val.app (op V)
          (cotangentSheafGenerator φ 1 V (MvPolynomial.X y)))
  have hl := evaluateDirectImageSection_linear g M p
  refine (congrArg (γ.val.app (op U)) hs).symm.trans (hm.symm.trans (hn.trans ?_))
  refine (congrArg (fun z => evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p (H.val.app (op V) z))
    hb).trans ?_
  refine (congrArg (evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p)
    (map_sub (H.val.app (op V)).hom _ _)).trans ?_
  let ev : ((moduleDirectImage g).obj M).val.obj (op V) → M.val.obj (op U) :=
    evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj M) g.geometric p
  have hs : ∀ x y : ((moduleDirectImage g).obj M).val.obj (op V), ev (x - y) = ev x - ev y :=
    fun x y => eq_sub_of_add_eq
      ((hl.1 (x - y) y).symm.trans (congrArg ev (sub_add_cancel x y)))
  exact hs _ _

include comm in
/-- The differential of the value of the homotopy is the value of the degree zero map. -/
theorem map_homotopyValue (d : M ⟶ N) (δ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 0 ⟶ N)
    (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M)
    (h : (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 0)) ≫ (moduleDirectImage g).map δ =
          H ≫ (moduleDirectImage g).map d)
    {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (y : (Poly φ 0).left.right.obj (op V)) :
    d.val.app (op U) (homotopyValue H p y) =
      δ.val.app (op U) (cotangentSheafGenerator φ' 0 U (stageValue φ φ' g a p y)) := by
  have hn := congrArg (fun k => evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj N) g.geometric p
    (k.val.app (op V) (cotangentSheafGenerator φ 0 V y))) h
  have hm := evaluateDirectImageSection_map g.geometric
    ((SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).map δ) p
    (((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 0))).val.app (op V) (cotangentSheafGenerator φ 0 V y))
  have hm' := evaluateDirectImageSection_map g.geometric
    ((SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).map d) p
    (H.val.app (op V) (cotangentSheafGenerator φ 0 V y))
  exact hm'.symm.trans (hn.symm.trans (hm.trans
    (congrArg (δ.val.app (op U)) (simplicialMap_value comm 0 p y))))

/-- The map of stages at a point sends a constant to the constant of its image. -/
theorem stageValue_C {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (t : A.obj.obj (op V)) :
    stageValue φ φ' g a p (MvPolynomial.C t) =
      MvPolynomial.C (cotangentPulledBackRingSections g.geometric a p t) :=
  PolynomialStageFaces.stage_map_C φ.hom φ'.hom _ _ t

/-- The map of stages at a point sends a variable to the variable of its image. -/
theorem stageValue_X {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (b : B.obj.obj (op V)) :
    stageValue φ φ' g a p (MvPolynomial.X b) =
      MvPolynomial.X (cotangentPulledBackRingSections g.geometric g.structureMap p b) :=
  PolynomialStageFaces.stage_map_X φ.hom φ'.hom _ _ b

/-- The map of stages at a point is additive. -/
theorem stageValue_add {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (x y : (Poly φ 0).left.right.obj (op V)) :
    stageValue φ φ' g a p (x + y) = stageValue φ φ' g a p x + stageValue φ φ' g a p y := by
  let m := TauCeti.PolynomialResolution.map
    (B := @CommAlgCat.of (A.obj.obj (op V)) _ (B.obj.obj (op V)) _
      (φ.hom.app (op V)).hom.toAlgebra)
    (C := @CommAlgCat.of (A'.obj.obj (op U)) _ (B'.obj.obj (op U)) _
      (φ'.hom.app (op U)).hom.toAlgebra)
    (cotangentPulledBackRingSections g.geometric a p)
    (cotangentPulledBackRingSections g.geometric g.structureMap p) 1
  exact (congrArg (fun z => (PresheafPolynomial.stageEquiv φ'.hom (op U) 1).symm z)
    ((congrArg (fun z => m z) (map_add (PresheafPolynomial.stageEquiv φ.hom (op V) 1) x y)).trans
      (map_add m _ _))).trans (map_add (PresheafPolynomial.stageEquiv φ'.hom (op U) 1).symm _ _)

/-- The map of stages at a point is multiplicative. -/
theorem stageValue_mul {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (x y : (Poly φ 0).left.right.obj (op V)) :
    stageValue φ φ' g a p (x * y) = stageValue φ φ' g a p x * stageValue φ φ' g a p y := by
  let m := TauCeti.PolynomialResolution.map
    (B := @CommAlgCat.of (A.obj.obj (op V)) _ (B.obj.obj (op V)) _
      (φ.hom.app (op V)).hom.toAlgebra)
    (C := @CommAlgCat.of (A'.obj.obj (op U)) _ (B'.obj.obj (op U)) _
      (φ'.hom.app (op U)).hom.toAlgebra)
    (cotangentPulledBackRingSections g.geometric a p)
    (cotangentPulledBackRingSections g.geometric g.structureMap p) 1
  exact (congrArg (fun z => (PresheafPolynomial.stageEquiv φ'.hom (op U) 1).symm z)
    ((congrArg (fun z => m z) (map_mul (PresheafPolynomial.stageEquiv φ.hom (op V) 1) x y)).trans
      (map_mul m _ _))).trans (map_mul (PresheafPolynomial.stageEquiv φ'.hom (op U) 1).symm _ _)

end Square

end HodgeAtoms.Stack.CocycleSections
