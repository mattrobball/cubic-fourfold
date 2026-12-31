module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Evaluation of a section of a direct image commutes with restriction at the
generalized point. -/
@[blueprint "evaluate_direct_image_section_point_map"]
theorem evaluateDirectImageSection_point_map (g : GeometricMorphism J K)
    (F : Sheaf K (Type w)) {V : C} {U U' : D} (f : U' ⟶ U)
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (x : (g.R.obj F).obj.obj (op V)) :
    evaluateDirectImageSection g
        ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p) x =
      F.obj.map f.op (evaluateDirectImageSection g p x) := by
  obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g F V
  rw [← he, ← he]
  exact NatTrans.naturality_apply (e x).hom f.op p

/-- Evaluation of a restricted section of a direct image is evaluation at the
image of the generalized point. -/
@[blueprint "evaluate_direct_image_section_section_map"]
theorem evaluateDirectImageSection_section_map (g : GeometricMorphism J K)
    (F : Sheaf K (Type w)) {V V' : C} (v : V' ⟶ V) {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U))
    (x : (g.R.obj F).obj.obj (op V)) :
    evaluateDirectImageSection g p ((g.R.obj F).obj.map v.op x) =
      evaluateDirectImageSection g
        ((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U) p) x := by
  have key : ∀ {W : C} (q : (g.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj W))).obj.obj (op U)) (y : (g.R.obj F).obj.obj (op W)),
      evaluateDirectImageSection g q y =
        (g.L.map (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W)
            (g.R.obj F)).symm (yonedaEquiv.symm y)) ≫
          (g.adj.homEquiv (g.R.obj F) F).symm (𝟙 _)).hom.app (op U) q := by
    intro W q y
    have h := evaluateDirectImageSection_transpose g
      ((g.adj.homEquiv (g.R.obj F) F).symm (𝟙 _)) q y
    rw [Equiv.apply_symm_apply] at h
    exact h
  rw [key, key]
  have e : ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V') (g.R.obj F)).symm
        (yonedaEquiv.symm ((g.R.obj F).obj.map v.op x)) =
      (presheafToSheaf J (Type w)).map (yoneda.map v) ≫
        ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) (g.R.obj F)).symm
          (yonedaEquiv.symm x) := by
    rw [← Adjunction.homEquiv_naturality_left_symm, yonedaEquiv_symm_naturality_left]
    rfl
  rw [e, g.L.map_comp, Category.assoc]
  rfl

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- The value at a generalized point of the pulled back section `m`. -/
@[blueprint "qc_module_pullback_point_value"]
noncomputable def modulePullbackPointValue (φ : RingedToposMorphism R S) (N : SheafOfModules.{w} (ringCatSheaf R))
    {W : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U))
    (m : N.val.obj (op W)) : ((modulePullback R S φ).obj N).val.obj (op U) :=
  evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj ((modulePullback R S φ).obj N))
    φ.geometric p ((modulePullbackUnitOnTypes φ N).hom.app (op W) m)

/-- The point value of a pulled back section is the evaluation of its unit section. -/
@[blueprint "qc_module_pullback_point_value_eq"]
theorem modulePullbackPointValue_eq (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) {W : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U))
    (m : N.val.obj (op W)) :
    modulePullbackPointValue φ N p m = evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj ((modulePullback R S φ).obj N))
      φ.geometric p ((modulePullbackUnitOnTypes φ N).hom.app (op W) m) := by
  rfl

/-- Restricting the value of a pulled back section restricts the point. -/
@[blueprint "qc_module_pullback_point_value_restrict"]
theorem modulePullbackPointValue_restrict (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) {W : C} {U U' : D} (f : U' ⟶ U)
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U))
    (m : N.val.obj (op W)) :
    modulePullbackPointValue φ N
        ((φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map f.op p) m =
      ((modulePullback R S φ).obj N).val.map f.op (modulePullbackPointValue φ N p m) :=
  evaluateDirectImageSection_point_map φ.geometric _ f p _

/-- The value of a restricted section is the value at the image of the point. -/
@[blueprint "qc_module_pullback_point_value_map"]
theorem modulePullbackPointValue_map (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) {W W' : C} (v : W' ⟶ W) {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W'))).obj.obj (op U))
    (m : N.val.obj (op W)) :
    modulePullbackPointValue φ N p (N.val.map v.op m) =
      modulePullbackPointValue φ N
        ((φ.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U) p)
        m := by
  have h1 := NatTrans.naturality_apply (modulePullbackUnitOnTypes φ N).hom v.op m
  exact (congrArg (evaluateDirectImageSection φ.geometric p) h1).trans
    (evaluateDirectImageSection_section_map φ.geometric _ v p _)

/-- Reading a module map into a direct image on underlying sheaves of sets does not change
its values. -/
theorem directImage_underlying_app (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) (M : SheafOfModules.{w} (ringCatSheaf S))
    (t : N ⟶ (moduleDirectImage φ).obj M) {W : C} (m : N.val.obj (op W)) :
    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map t ≫
        (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app M).hom.app (op W) m =
      (show ((moduleDirectImage φ).obj M).val.obj (op W) from t.val.app (op W) m) := by
  have h1 : ∀ {X Y Z : Sheaf J (Type w)} (f : X ⟶ Y) (e : Y = Z) (x : X.obj.obj (op W)),
      HEq ((f ≫ eqToHom e).hom.app (op W) x) (f.hom.app (op W) x) := by
    intro X Y Z f e x
    subst e
    rw [eqToHom_refl, Category.comp_id]
  have h2 : (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app M =
      eqToHom (Functor.congr_obj (moduleDirectImage_comp_underlying φ) M) := by
    rw [eqToIso.hom, eqToHom_app]
  rw [h2]
  refine (eq_of_heq (h1 ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})).map t)
    (Functor.congr_obj (moduleDirectImage_comp_underlying φ) M) m)).trans ?_
  rfl

/-- The value of a pulled back section is semilinear along the ring map at the point. -/
@[blueprint "qc_module_pullback_point_value_linear"]
theorem modulePullbackPointValue_linear (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) {W : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U)) :
    (∀ x y : N.val.obj (op W), modulePullbackPointValue φ N p (x + y) =
        modulePullbackPointValue φ N p x + modulePullbackPointValue φ N p y) ∧
    ∀ (b : (ringCatSheaf R).obj.obj (op W)) (x : N.val.obj (op W)),
      modulePullbackPointValue φ N p (b • x) =
        (show (ringCatSheaf S).obj.obj (op U) from
          cotangentPulledBackRingSections φ.geometric φ.structureMap p b) •
            modulePullbackPointValue φ N p x := by
  let P := (modulePullback R S φ).obj N
  let T := (moduleDirectImage φ).obj P
  let ev : T.val.obj (op W) → P.val.obj (op U) := fun x =>
    evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj P) φ.geometric p x
  let t : N.val.obj (op W) →ₗ[(ringCatSheaf R).obj.obj (op W)] T.val.obj (op W) :=
    (((modulePullbackDirectImageAdjunction R S φ).unit.app N).val.app (op W)).hom
  have hu : ∀ m : N.val.obj (op W), modulePullbackPointValue φ N p m = ev (t m) := by
    intro m
    have h3 : (modulePullbackUnitOnTypes φ N).hom.app (op W) m =
        (show T.val.obj (op W) from t m) := by
      rw [modulePullbackUnitOnTypes_apply]
      exact directImage_underlying_app φ N _ _ m
    exact congrArg (evaluateDirectImageSection φ.geometric p) h3
  have hlin : (∀ x y : T.val.obj (op W), ev (x + y) = ev x + ev y) ∧
      ∀ (b : (ringCatSheaf R).obj.obj (op W)) (x : T.val.obj (op W)), ev (b • x) =
        (show (ringCatSheaf S).obj.obj (op U) from
          cotangentPulledBackRingSections φ.geometric φ.structureMap p b) • ev x :=
    evaluateDirectImageSection_linear φ P p
  refine ⟨fun x y => ?_, fun b x => ?_⟩
  · rw [hu, hu, hu, map_add]
    exact hlin.1 _ _
  · rw [hu, hu, map_smul]
    exact hlin.2 b _

/-- Taking values at a point carries spans to spans. -/
@[blueprint "qc_module_pullback_point_value_mem_span"]
theorem modulePullbackPointValue_mem_span (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) {W : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U))
    {I : Type w} (x : I → N.val.obj (op W)) (m : N.val.obj (op W))
    (hm : m ∈ Submodule.span ((ringCatSheaf R).obj.obj (op W)) (Set.range x)) :
    modulePullbackPointValue φ N p m ∈ Submodule.span ((ringCatSheaf S).obj.obj (op U))
      (Set.range fun i => modulePullbackPointValue φ N p (x i)) := by
  have hlin := modulePullbackPointValue_linear φ N p
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    have h0 : modulePullbackPointValue φ N p (0 : N.val.obj (op W)) = 0 := by
      have h := hlin.1 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    rw [h0]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [hlin.1]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [hlin.2]
    exact Submodule.smul_mem _ _ ha

end HodgeAtoms.Stack
