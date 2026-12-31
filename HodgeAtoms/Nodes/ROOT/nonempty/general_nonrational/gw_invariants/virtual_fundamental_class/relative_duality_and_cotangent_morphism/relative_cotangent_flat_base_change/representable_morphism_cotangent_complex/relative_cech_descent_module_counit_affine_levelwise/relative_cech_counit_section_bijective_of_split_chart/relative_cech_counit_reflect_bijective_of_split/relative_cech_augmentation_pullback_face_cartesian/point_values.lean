module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_simplicial_map_of_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

section Geometric

variable {C D B : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}

/-- Evaluating at a point of a composite geometric morphism is evaluating twice. -/
theorem evaluateDirectImageSection_comp
    (g₁ : GeometricMorphism J K) (g₂ : GeometricMorphism K H) {F : Sheaf H (Type (u + 1))}
    {V : C} {U : D} {X : B}
    (p : (g₁.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (p' : (g₂.L.obj ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op X))
    (z : ((g₁.comp g₂).R.obj F).obj.obj (op V)) :
    evaluateDirectImageSection (g₁.comp g₂)
        (show ((g₁.comp g₂).L.obj ((presheafToSheaf J (Type (u + 1))).obj
            (yoneda.obj V))).obj.obj (op X) from
          (g₂.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm p))).hom.app (op X) p') z =
      evaluateDirectImageSection g₂ p'
        (evaluateDirectImageSection (F := g₂.R.obj F) g₁ p z) := by
  let cz := ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm z)
  let φ := (g₁.adj.homEquiv _ _).symm cz
  have key : ((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm (evaluateDirectImageSection (F := g₂.R.obj F) g₁ p z)) =
      ((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm p) ≫ φ := by
    rw [← Adjunction.homEquiv_naturality_right_symm]
    exact congrArg _ (yonedaEquiv_symm_naturality_right U φ.hom p).symm
  have hφ : φ = g₁.L.map cz ≫ g₁.adj.counit.app (g₂.R.obj F) := g₁.adj.homEquiv_counit _ _ cz
  have hc : ((g₁.adj.comp g₂.adj).homEquiv _ _).symm cz = (g₂.adj.homEquiv _ _).symm φ := by
    refine ((g₁.adj.comp g₂.adj).homEquiv_counit _ _ cz).trans ?_
    refine Eq.trans ?_ (g₂.adj.homEquiv_counit _ _ φ).symm
    rw [hφ]
    change g₂.L.map (g₁.L.map cz) ≫ (g₂.L.map (g₁.adj.counit.app (g₂.R.obj F)) ≫
      g₂.adj.counit.app F) = _
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g₂.adj.counit.app F) (g₂.L.map_comp _ _).symm)
  have e : evaluateDirectImageSection g₂ p'
        (evaluateDirectImageSection (F := g₂.R.obj F) g₁ p z) =
      ((g₂.adj.homEquiv _ _).symm
        (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
          (yonedaEquiv.symm (evaluateDirectImageSection (F := g₂.R.obj F) g₁ p z)))).hom.app
        (op X) p' := rfl
  rw [e, key, Adjunction.homEquiv_naturality_left_symm]
  change (((g₁.adj.comp g₂.adj).homEquiv _ _).symm cz).hom.app (op X) _ = _
  rw [hc]
  rfl

/-- The direct-image comparison of an invertible 2-morphism is the inverse of the conjugate of
its inverse-image comparison. -/
theorem geometricIso_beta_conjugate {g g' : GeometricMorphism J K}
    (e : GeometricMorphism.Iso g g') (F : Sheaf K (Type (u + 1))) :
    e.beta.hom.app F ≫ (conjugateEquiv g'.adj g.adj e.alpha.hom).app F = 𝟙 _ := by
  have h := congrArg (fun n => n.app F) (conjugateEquiv_comm g.adj g'.adj e.alpha.hom_inv_id)
  rw [geometricIso_beta_eq_conjugate e]
  exact h

end Geometric

section Modules

variable {C D B : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify H AddCommGrpCat.{u + 1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
  {T : Sheaf H CommRingCat.{u + 1}}

/-- The unit of module pullback on sections, read on the underlying sheaf of sets. -/
theorem modulePullbackUnitOnTypes_section (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{u + 1} (ringCatSheaf R)) (V : C) (m : M.val.obj (op V)) :
    (modulePullbackUnitOnTypes φ M).hom.app (op V) m =
      (((modulePullbackDirectImageAdjunction R S φ).unit.app M).val.app (op V)).hom m := by
  rw [modulePullbackUnitOnTypes_apply]
  exact directImage_underlying_app φ M _ _ m

/-- The mate on types of a module map out of a pullback takes on each section the value of the
adjoint module map. -/
theorem modulePullbackMateOnTypes_homEquiv_section (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{u + 1} (ringCatSheaf R))
    (N : SheafOfModules.{u + 1} (ringCatSheaf S)) (a : (modulePullback R S φ).obj M ⟶ N)
    (V : C) (m : M.val.obj (op V)) :
    (modulePullbackMateOnTypes φ M N a).hom.app (op V) m =
      ((((modulePullbackDirectImageAdjunction R S φ).homEquiv M N a).val.app (op V)).hom m) := by
  refine (modulePullbackMateOnTypes_section φ M N a (op V) m).trans ?_
  rw [modulePullbackUnitOnTypes_section]
  refine ((CategoryTheory.Sheaf.moduleDirectImage_map_app φ a (op V) _).symm.trans ?_)
  exact (congrArg (fun z : M ⟶ (moduleDirectImage φ).obj N => (z.val.app (op V)).hom m)
    ((modulePullbackDirectImageAdjunction R S φ).homEquiv_unit M N a)).symm

/-- Evaluating a module map on a pulled back section at a point is evaluating its mate. -/
theorem modulePullbackPointValue_app (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{u + 1} (ringCatSheaf R))
    (N' : SheafOfModules.{u + 1} (ringCatSheaf S)) (α : (modulePullback R S φ).obj N ⟶ N')
    {W : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj (op U))
    (m : N.val.obj (op W)) :
    (α.val.app (op U)).hom (modulePullbackPointValue φ N p m) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N')
        φ.geometric p ((modulePullbackMateOnTypes φ N N' α).hom.app (op W) m) := by
  rw [modulePullbackPointValue_eq]
  have h1 := modulePullbackMateOnTypes_section φ N N' α (op W) m
  exact ((congrArg (evaluateDirectImageSection φ.geometric p) h1).trans
    (evaluateDirectImageSection_map φ.geometric _ p _)).symm

/-- The 2-morphism comparison of module pullbacks moves the point of a pulled back section. -/
theorem modulePullbackPointValue_twoIso {f₁ f₂ : RingedToposMorphism R S}
    (e : RingedToposMorphism.Iso f₁ f₂) (M : SheafOfModules.{u + 1} (ringCatSheaf R))
    {V : C} {U : D}
    (p : (f₁.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (m : M.val.obj (op V)) :
    (((modulePullbackTwoIso e).hom.app M).val.app (op U)).hom (modulePullbackPointValue f₁ M p m) =
      modulePullbackPointValue f₂ M
        ((e.toGeometricIso.alpha.hom.app
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op U) p) m := by
  rw [modulePullbackPointValue_app, modulePullbackPointValue_eq]
  let F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})).obj ((modulePullback R S f₂).obj M)
  let y : (f₁.geometric.R.obj F).obj.obj (op V) :=
    (modulePullbackMateOnTypes f₁ M _ ((modulePullbackTwoIso e).hom.app M)).hom.app (op V) m
  have hy1 : y = (((moduleDirectImage f₁).map ((modulePullbackTwoIso e).hom.app M)).val.app
      (op V)).hom ((((modulePullbackDirectImageAdjunction R S f₁).unit.app M).val.app
        (op V)).hom m) := by
    refine (modulePullbackMateOnTypes_section f₁ M _ _ (op V) m).trans ?_
    rw [modulePullbackUnitOnTypes_section]
    exact (CategoryTheory.Sheaf.moduleDirectImage_map_app f₁ _ (op V) _).symm
  have h := congrArg (fun φ => (φ.val.app (op V)).hom m) (modulePullbackTwoIso_unit_pub e M)
  have h' : (((moduleDirectImageTwoIso e).inv.app ((modulePullback R S f₂).obj M)).val.app
        (op V)).hom ((((moduleDirectImage f₁).map ((modulePullbackTwoIso e).hom.app M)).val.app
          (op V)).hom ((((modulePullbackDirectImageAdjunction R S f₁).unit.app M).val.app
            (op V)).hom m)) =
      (((modulePullbackDirectImageAdjunction R S f₂).unit.app M).val.app (op V)).hom m := h
  rw [← hy1, sheafMod_directImageTwoIso_inv_app_pub] at h'
  have hu : (e.toGeometricIso.beta.hom.app F).hom.app (op V) y =
      (modulePullbackUnitOnTypes f₂ M).hom.app (op V) m :=
    h'.trans (modulePullbackUnitOnTypes_section f₂ M V m).symm
  have hy : ((conjugateEquiv f₂.geometric.adj f₁.geometric.adj
        e.toGeometricIso.alpha.hom).app F).hom.app (op V)
        ((modulePullbackUnitOnTypes f₂ M).hom.app (op V) m) = y := by
    rw [← hu]
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (geometricIso_beta_conjugate e.toGeometricIso F)) (op V)) y
  change evaluateDirectImageSection (F := F) f₁.geometric p y = _
  rw [← hy]
  exact evaluateDirectImageSection_conjugate _ p _

/-- A module map into a direct image followed by the direct image of a module map into a
direct image, read on underlying sheaves of sets, has the value of the composite module map
on each section. -/
theorem moduleDirectImage_two_underlying_section (φ : RingedToposMorphism R S)
    (ψ : RingedToposMorphism S T) (M : SheafOfModules.{u + 1} (ringCatSheaf R))
    (N : SheafOfModules.{u + 1} (ringCatSheaf S)) (P : SheafOfModules.{u + 1} (ringCatSheaf T))
    (b : M ⟶ (moduleDirectImage φ).obj N) (a : N ⟶ (moduleDirectImage ψ).obj P) (V : C)
    (m : M.val.obj (op V)) :
    (φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).map a ≫
        (eqToIso (moduleDirectImage_comp_underlying ψ)).hom.app P)).hom.app (op V)
      (((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).map b ≫
        (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app N).hom.app (op V) m) =
      (((moduleDirectImage φ).map a).val.app (op V)).hom ((b.val.app (op V)).hom m) := by
  rfl

/-- The two pullback units on types, applied in turn, are the two module pullback units. -/
theorem modulePullbackUnitOnTypes_comp_section (φ : RingedToposMorphism R S)
    (ψ : RingedToposMorphism S T) (M : SheafOfModules.{u + 1} (ringCatSheaf R)) (V : C)
    (m : M.val.obj (op V)) :
    (φ.geometric.R.map (modulePullbackUnitOnTypes ψ ((modulePullback R S φ).obj M))).hom.app (op V)
        ((modulePullbackUnitOnTypes φ M).hom.app (op V) m) =
      (((moduleDirectImage φ).map ((modulePullbackDirectImageAdjunction S T ψ).unit.app
          ((modulePullback R S φ).obj M))).val.app (op V)).hom
        ((((modulePullbackDirectImageAdjunction R S φ).unit.app M).val.app (op V)).hom m) := by
  rw [modulePullbackUnitOnTypes_apply, modulePullbackUnitOnTypes_apply]
  exact moduleDirectImage_two_underlying_section φ ψ M _ _ _ _ V m

/-- The adjoint mate of the composition comparison of module pullbacks is the two pullback units
applied in turn. -/
theorem modulePullbackCompIso_mate_section (f : RingedToposMorphism R S)
    (g : RingedToposMorphism S T) (M : SheafOfModules.{u + 1} (ringCatSheaf R)) (V : C)
    (m : M.val.obj (op V)) :
    (modulePullbackMateOnTypes (f.comp g) M _
        ((modulePullbackCompIso f g).hom.app M)).hom.app (op V) m =
      (f.geometric.R.map (modulePullbackUnitOnTypes g ((modulePullback R S f).obj M))).hom.app (op V)
        ((modulePullbackUnitOnTypes f M).hom.app (op V) m) := by
  have h := congrArg (fun φ => (φ.val.app (op V)).hom m) (modulePullbackCompIso_unit_pub f g M)
  have h' : (((moduleDirectImageCompIso f g).inv.app
        ((modulePullback S T g).obj ((modulePullback R S f).obj M))).val.app (op V)).hom
        ((((moduleDirectImage (f.comp g)).map ((modulePullbackCompIso f g).hom.app M)).val.app
          (op V)).hom ((((modulePullbackDirectImageAdjunction R T (f.comp g)).unit.app
            M).val.app (op V)).hom m)) =
      (((moduleDirectImage f).map ((modulePullbackDirectImageAdjunction S T g).unit.app
        ((modulePullback R S f).obj M))).val.app (op V)).hom
        ((((modulePullbackDirectImageAdjunction R S f).unit.app M).val.app (op V)).hom m) := h
  replace h' := (sheafMod_directImageCompIso_inv_app_pub f g _ (op V) _).symm.trans h'
  refine (modulePullbackMateOnTypes_section (f.comp g) M _ _ (op V) m).trans ?_
  rw [modulePullbackUnitOnTypes_section (f.comp g)]
  refine ((CategoryTheory.Sheaf.moduleDirectImage_map_app (f.comp g) _ (op V) _).symm.trans
    (h'.trans ?_))
  exact (modulePullbackUnitOnTypes_comp_section f g M V m).symm

/-- The composition comparison of module pullbacks evaluates a section pulled back along a
composite as the section pulled back twice. -/
theorem modulePullbackPointValue_compIso (f : RingedToposMorphism R S)
    (g : RingedToposMorphism S T) (M : SheafOfModules.{u + 1} (ringCatSheaf R))
    {V : C} {U : D} {X : B}
    (p : (f.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (p' : (g.geometric.L.obj
      ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op X))
    (m : M.val.obj (op V)) :
    (((modulePullbackCompIso f g).hom.app M).val.app (op X)).hom
        (modulePullbackPointValue (f.comp g) M
          (show ((f.comp g).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
              (yoneda.obj V))).obj.obj (op X) from
            (g.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
              (yonedaEquiv.symm p))).hom.app (op X) p') m) =
      modulePullbackPointValue g ((modulePullback R S f).obj M) p'
        (modulePullbackPointValue f M p m) := by
  refine (modulePullbackPointValue_app (f.comp g) M _ _ _ m).trans ?_
  let N := (modulePullback R S f).obj M
  let F := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
    sheafCompose H (forget AddCommGrpCat.{u + 1})).obj ((modulePullback S T g).obj N)
  let z : ((f.geometric.comp g.geometric).R.obj F).obj.obj (op V) :=
    (f.geometric.R.map (modulePullbackUnitOnTypes g N)).hom.app (op V)
      ((modulePullbackUnitOnTypes f M).hom.app (op V) m)
  have hz : (modulePullbackMateOnTypes (f.comp g) M _
        ((modulePullbackCompIso f g).hom.app M)).hom.app (op V) m = z :=
    modulePullbackCompIso_mate_section f g M V m
  refine (congrArg (evaluateDirectImageSection (F := F) (f.comp g).geometric _) hz).trans ?_
  refine (evaluateDirectImageSection_comp f.geometric g.geometric p p' z).trans ?_
  rw [modulePullbackPointValue_eq g, modulePullbackPointValue_eq f]
  exact congrArg (evaluateDirectImageSection g.geometric p')
    (evaluateDirectImageSection_map f.geometric (modulePullbackUnitOnTypes g N) p _)

end Modules

end HodgeAtoms.Stack
