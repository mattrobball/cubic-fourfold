module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cocycle_algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cocycle_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.generator_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.pointwise_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.polynomial_stage_faces

/-!
# Lifting a ring map from a null-homotopy of the cotangent map

A square of sheaves of rings `A ⟶ B`, `A' ⟶ B'` with `A' ⟶ B'` surjective of kernel `J` has a
diagonal `B ⟶ A'` as soon as the cotangent map composed with the class of the kernel is
null-homotopic: on sections the diagonal sends `b` to the unique lift `a'` of its image with
`γ (d[a']) + H (d[b]) = 0`.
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
section Restriction

/-- Restriction of a variable of a polynomial presheaf. -/
private theorem polyG_restrict_X {R : Cᵒᵖ ⥤ CommRingCat.{w}} (Y : Under R) {V V' : Cᵒᵖ}
    (f : V ⟶ V') (x : Y.right.obj V) :
    ((PolyG R).obj Y).right.map f (MvPolynomial.X x) = MvPolynomial.X (Y.right.map f x) :=
  (PresheafPolynomial.polynomial_map_generators R ((PolyR R).obj Y) f).2 x

/-- Restriction of a variable of the degree zero stage. -/
private theorem zero_restrict_X (φ : A ⟶ B) {V V' : C} (f : V' ⟶ V) (b : B.obj.obj (op V)) :
    (Poly φ 0).left.right.map f.op (MvPolynomial.X b) = MvPolynomial.X (B.obj.map f.op b) :=
  polyG_restrict_X (Under.mk φ.hom) f.op b

/-- Restriction of a constant of the degree zero stage. -/
private theorem zero_restrict_C (φ : A ⟶ B) {V V' : C} (f : V' ⟶ V) (t : A.obj.obj (op V)) :
    (Poly φ 0).left.right.map f.op (MvPolynomial.C t) = MvPolynomial.C (A.obj.map f.op t) :=
  (NatTrans.naturality_apply (Poly φ 0).left.hom f.op t).symm

/-- Restriction of a variable of the degree one stage. -/
private theorem one_restrict_X (φ : A ⟶ B) {V V' : C} (f : V' ⟶ V)
    (q : (Poly φ 0).left.right.obj (op V)) :
    (Poly φ 1).left.right.map f.op (MvPolynomial.X q) =
      MvPolynomial.X ((Poly φ 0).left.right.map f.op q) :=
  polyG_restrict_X ((PolyG A.obj).obj (Under.mk φ.hom)) f.op q

/-- Pulled back sections commute with restriction of the point. -/
private theorem pulledBack_point_map (g : GeometricMorphism J K)
    (a : (ringedInverseImage g).obj A ⟶ A') {V : C} {U U' : D} (f : U' ⟶ U)
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (x : A.obj.obj (op V)) :
    cotangentPulledBackRingSections g a
        ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p) x =
      A'.obj.map f.op (cotangentPulledBackRingSections g a p x) :=
  (evaluateDirectImageSection_ring g a _ x).symm.trans
    ((evaluateDirectImageSection_point_map g
      ((sheafCompose K (forget CommRingCat.{w})).obj A') f p _).trans
      (congrArg (A'.obj.map f.op) (evaluateDirectImageSection_ring g a p x)))

/-- Pulling back a restricted section is pulling back at the image of the point. -/
private theorem pulledBack_section_map (g : GeometricMorphism J K)
    (a : (ringedInverseImage g).obj A ⟶ A') {V V' : C} {U : D} (v : V' ⟶ V)
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U))
    (x : A.obj.obj (op V)) :
    cotangentPulledBackRingSections g a p (A.obj.map v.op x) =
      cotangentPulledBackRingSections g a
        ((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U) p) x := by
  refine (evaluateDirectImageSection_ring g a p _).symm.trans
    (Eq.trans ?_ (evaluateDirectImageSection_ring g a _ x))
  refine (congrArg (evaluateDirectImageSection
    (F := (sheafCompose K (forget CommRingCat.{w})).obj A') g p)
    (NatTrans.naturality_apply (((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv
      _ _) a).hom v.op x)).trans ?_
  exact evaluateDirectImageSection_section_map g
    ((sheafCompose K (forget CommRingCat.{w})).obj A') v p _

/-- Two sections that agree on a cover are equal. -/
private theorem section_ext_of_sieve (F : Sheaf K (Type w)) {U : D} (S : Sieve U) (hS : S ∈ K U)
    (x y : F.obj.obj (op U))
    (h : ∀ ⦃U' : D⦄ (f : U' ⟶ U), S f → F.obj.map f.op x = F.obj.map f.op y) : x = y :=
  ((isSheaf_iff_isSheaf_of_type K F.obj).1 F.property S hS).isSeparatedFor.ext
    (fun _ f hf => h f hf)

end Restriction

section Lift

variable {φ : A ⟶ B} {φ' : A' ⟶ B'} {g : RingedToposMorphism B B'}
  {a : (ringedInverseImage g.geometric).obj A ⟶ A'}
  {M N I : SheafOfModules.{w} (ringCatSheaf B')}

/-- The section `a'` is the value at `b` of the diagonal given by the null-homotopy. -/
private def LiftsAt (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M)
    {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (b : B.obj.obj (op V)) (a' : A'.obj.obj (op U)) : Prop :=
  φ'.hom.app (op U) a' = cotangentPulledBackRingSections g.geometric g.structureMap p b ∧
    cocycleValue γ U (MvPolynomial.X (MvPolynomial.C a')) +
      homotopyValue H p (MvPolynomial.X b) = 0

/-- The expression whose vanishing characterizes the diagonal commutes with restriction. -/
private theorem value_restrict (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M)
    {V : C} {U U' : D} (f : U' ⟶ U) (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (b : B.obj.obj (op V))
    (a' : A'.obj.obj (op U)) :
    cocycleValue γ U' (MvPolynomial.X (MvPolynomial.C (A'.obj.map f.op a'))) +
        homotopyValue H ((g.geometric.L.obj
          ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p) (MvPolynomial.X b) =
      M.val.map f.op (cocycleValue γ U (MvPolynomial.X (MvPolynomial.C a')) +
        homotopyValue H p (MvPolynomial.X b)) := by
  have e : (Poly φ' 1).left.right.map f.op (MvPolynomial.X (MvPolynomial.C a')) =
      MvPolynomial.X (MvPolynomial.C (A'.obj.map f.op a')) :=
    (one_restrict_X φ' f _).trans (congrArg MvPolynomial.X (zero_restrict_C φ' f a'))
  have h₁ := (congrArg (cocycleValue γ U') e).symm.trans (cocycleValue_restrict γ f _)
  have h₂ := homotopyValue_restrict H f p (MvPolynomial.X b)
  exact (congrArg₂ (· + ·) h₁ h₂).trans (map_add (M.val.map f.op).hom _ _).symm

private theorem liftsAt_restrict {γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M} {H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M}
    {V : C} {U U' : D} (f : U' ⟶ U) {p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)} {b : B.obj.obj (op V)}
    {a' : A'.obj.obj (op U)} (h : LiftsAt γ H p b a') :
    LiftsAt γ H ((g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p) b
        (A'.obj.map f.op a') :=
  ⟨(NatTrans.naturality_apply φ'.hom f.op a').trans
      ((congrArg (B'.obj.map f.op) h.1).trans
        (pulledBack_point_map g.geometric g.structureMap f p b).symm),
    (value_restrict γ H f p b a').trans
      ((congrArg (M.val.map f.op) h.2).trans (map_zero (M.val.map f.op).hom))⟩

private theorem liftsAt_section {γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M} {H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M}
    {V V' : C} {U : D} (v : V' ⟶ V) {p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U)} {b : B.obj.obj (op V)}
    {a' : A'.obj.obj (op U)}
    (h : LiftsAt γ H ((g.geometric.L.map
      ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U) p) b a') :
    LiftsAt γ H p (B.obj.map v.op b) a' :=
  ⟨h.1.trans (pulledBack_section_map g.geometric g.structureMap v p b).symm,
    (congrArg (fun z => cocycleValue γ U (MvPolynomial.X (MvPolynomial.C a')) + z)
      ((congrArg (homotopyValue H p) (zero_restrict_X φ v b)).symm.trans
        (homotopyValue_section H v p (MvPolynomial.X b)))).trans h.2⟩

/-- The map of degree zero stages at a point is a ring map. -/
private theorem exists_stage_ringHom (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A') {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    ∃ μ : (Poly φ 0).left.right.obj (op V) →+* (Poly φ' 0).left.right.obj (op U),
      ∀ y, μ y = stageValue φ φ' g a p y := by
  have h₀ : stageValue φ φ' g a p 0 = 0 :=
    (congrArg (stageValue φ φ' g a p) (map_zero MvPolynomial.C).symm).trans
      ((stageValue_C p 0).trans ((congrArg MvPolynomial.C (map_zero _)).trans (map_zero _)))
  have h₁ : stageValue φ φ' g a p 1 = 1 :=
    (congrArg (stageValue φ φ' g a p) (map_one MvPolynomial.C).symm).trans
      ((stageValue_C p 1).trans ((congrArg MvPolynomial.C (map_one _)).trans (map_one _)))
  exact ⟨{ toFun := stageValue φ φ' g a p
           map_one' := h₁
           map_zero' := h₀
           map_mul' := stageValue_mul p
           map_add' := stageValue_add p }, fun _ => rfl⟩

variable (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')

/-- The faces of a variable of the degree one stage, and the value of a cocycle on faces. -/
private theorem cocycleValue_faces (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (hγ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 2 1 ≫ γ = 0) (U : D)
    (u : (Poly φ' 1).left.right.obj (op U)) :
    cocycleValue γ U u =
      cocycleValue γ U (MvPolynomial.X ((((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (0 : Fin 2)).op).left.right.app (op U)).hom u)) -
        cocycleValue γ U (MvPolynomial.X ((((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (1 : Fin 2)).op).left.right.app (op U)).hom u)) :=
  cocycleValue_boundary γ hγ U u

include comm in
private theorem liftsAt_const {γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M} {H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M}
    (hH : (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 1)) ≫ (moduleDirectImage g).map γ = ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).d 1 0 ≫ H)
    {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (t : A.obj.obj (op V)) :
    LiftsAt γ H p (φ.hom.app (op V) t) (cotangentPulledBackRingSections g.geometric a p t) := by
  refine ⟨RingHom.congr_fun
    (cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm p) t, ?_⟩
  have e := cocycleValue_stageValue comm γ H hH p (MvPolynomial.C t)
  have e₁ := congrArg (fun z => cocycleValue γ U (MvPolynomial.X z)) (stageValue_C (φ := φ)
    (φ' := φ') (g := g) (a := a) p t)
  have e₂ := congrArg (fun z => homotopyValue H p (MvPolynomial.X z))
    (PolynomialStageFaces.zero_hom_C φ.hom (op V) t)
  have e₃ := homotopyValue_C H p t
  have e₄ := e₁.symm.trans (e.trans (congrArg₂ (· - ·) e₃ e₂))
  exact (congrArg (· + _) e₄).trans (by rw [zero_sub]; exact neg_add_cancel _)

include comm in
private theorem liftsAt_add {γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M} {H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M}
    (hγ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 2 1 ≫ γ = 0)
    (hH : (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 1)) ≫ (moduleDirectImage g).map γ = ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).d 1 0 ≫ H)
    {V : C} {U : D} {p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)} {b₁ b₂ : B.obj.obj (op V)} {a₁ a₂ : A'.obj.obj (op U)}
    (h₁ : LiftsAt γ H p b₁ a₁) (h₂ : LiftsAt γ H p b₂ a₂) :
    LiftsAt γ H p (b₁ + b₂) (a₁ + a₂) := by
  obtain ⟨μ, hμ⟩ := exists_stage_ringHom φ φ' g a p
  refine ⟨(map_add (φ'.hom.app (op U)).hom _ _).trans
    ((congrArg₂ (· + ·) h₁.1 h₂.1).trans (map_add _ _ _).symm), ?_⟩
  exact CocycleAlgebra.lift_add (φ' := (φ'.hom.app (op U)).hom)
    (β := cotangentPulledBackRingSections g.geometric g.structureMap p)
    (ε := ((Poly φ 0).hom.right.app (op V)).hom) (x := MvPolynomial.X)
    (c' := ((Poly φ' 0).left.hom.app (op U)).hom) (x' := MvPolynomial.X)
    (ε' := ((Poly φ' 0).hom.right.app (op U)).hom) (μ := μ) (X' := MvPolynomial.X)
    (d₀ := (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (0 : Fin 2)).op).left.right.app (op U)).hom) (d₁ := (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (1 : Fin 2)).op).left.right.app (op U)).hom)
    (G := cocycleValue γ U) (h := homotopyValue H p)
    (PolynomialStageFaces.zero_hom_C φ'.hom (op U)) (PolynomialStageFaces.zero_hom_X φ.hom (op V))
    (fun b => (hμ _).trans (stageValue_X p b))
    (PolynomialStageFaces.δ_zero_X φ'.hom (op U)) (PolynomialStageFaces.δ_one_X φ'.hom (op U))
    (cocycleValue_add γ U) (cocycleValue_faces γ hγ U) (homotopyValue_add H p)
    (fun y => (congrArg (fun z => cocycleValue γ U (MvPolynomial.X z)) (hμ y)).trans
      (cocycleValue_stageValue comm γ H hH p y)) h₁.1 h₂.1 h₁.2 h₂.2

include comm in
private theorem liftsAt_mul {γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M} {H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M}
    (hγ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 2 1 ≫ γ = 0)
    (hH : (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 1)) ≫ (moduleDirectImage g).map γ = ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).d 1 0 ≫ H)
    {V : C} {U : D} {p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)} {b₁ b₂ : B.obj.obj (op V)} {a₁ a₂ : A'.obj.obj (op U)}
    (h₁ : LiftsAt γ H p b₁ a₁) (h₂ : LiftsAt γ H p b₂ a₂) :
    LiftsAt γ H p (b₁ * b₂) (a₁ * a₂) := by
  obtain ⟨μ, hμ⟩ := exists_stage_ringHom φ φ' g a p
  refine ⟨(map_mul (φ'.hom.app (op U)).hom _ _).trans
    ((congrArg₂ (· * ·) h₁.1 h₂.1).trans (map_mul _ _ _).symm), ?_⟩
  let : Module (B'.obj.obj (op U)) (M.val.obj (op U)) :=
    inferInstanceAs (Module ((ringCatSheaf B').obj.obj (op U)) (M.val.obj (op U)))
  exact CocycleAlgebra.lift_mul (φ' := (φ'.hom.app (op U)).hom)
    (β := cotangentPulledBackRingSections g.geometric g.structureMap p)
    (ε := ((Poly φ 0).hom.right.app (op V)).hom) (x := MvPolynomial.X)
    (c' := ((Poly φ' 0).left.hom.app (op U)).hom) (x' := MvPolynomial.X)
    (ε' := ((Poly φ' 0).hom.right.app (op U)).hom) (μ := μ) (X' := MvPolynomial.X)
    (d₀ := (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (0 : Fin 2)).op).left.right.app (op U)).hom) (d₁ := (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (1 : Fin 2)).op).left.right.app (op U)).hom)
    (ε₁ := ((Poly φ' 1).hom.right.app (op U)).hom)
    (G := cocycleValue γ U) (h := homotopyValue H p)
    (PolynomialStageFaces.zero_hom_C φ'.hom (op U)) (PolynomialStageFaces.zero_hom_X φ.hom (op V))
    (fun b => (hμ _).trans (stageValue_X p b))
    (PolynomialStageFaces.δ_zero_X φ'.hom (op U)) (PolynomialStageFaces.δ_one_X φ'.hom (op U))
    (PolynomialStageFaces.one_hom_X φ'.hom (op U))
    (cocycleValue_mul γ U) (cocycleValue_faces γ hγ U) (homotopyValue_mul H p)
    (fun y => (congrArg (fun z => cocycleValue γ U (MvPolynomial.X z)) (hμ y)).trans
      (cocycleValue_stageValue comm γ H hH p y)) h₁.1 h₂.1 h₁.2 h₂.2

private theorem liftsAt_unique {γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M} {H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M}
    (hγ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 2 1 ≫ γ = 0) (ι : I ⟶ M) [Mono ι]
    (m : ∀ U : D, I.val.obj (op U) → A'.obj.obj (op U)) (hm₀ : ∀ U, m U 0 = 0)
    (hker : ∀ (U : D) (j : A'.obj.obj (op U)), φ'.hom.app (op U) j = 0 → ∃ t, m U t = j)
    (hι : ∀ (U : D) (t : I.val.obj (op U)), ι.val.app (op U) t =
      cocycleValue γ U (MvPolynomial.X (MvPolynomial.C (m U t))) -
        cocycleValue γ U (MvPolynomial.X (MvPolynomial.C 0)))
    {V : C} {U : D} {p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)} {b : B.obj.obj (op V)} {a₁ a₂ : A'.obj.obj (op U)}
    (h₁ : LiftsAt γ H p b a₁) (h₂ : LiftsAt γ H p b a₂) : a₁ = a₂ := by
  have hinj : Function.Injective (ι.val.app (op U)) := by
    have : Mono ((SheafOfModules.forget (ringCatSheaf B') ⋙
        PresheafOfModules.evaluation (ringCatSheaf B').obj (op U)).map ι) := inferInstance
    exact (ModuleCat.mono_iff_injective _).1 this
  exact CocycleAlgebra.lift_unique (φ' := (φ'.hom.app (op U)).hom)
    (β := cotangentPulledBackRingSections g.geometric g.structureMap p)
    (c' := ((Poly φ' 0).left.hom.app (op U)).hom) (x' := MvPolynomial.X) (x := MvPolynomial.X)
    (ε' := ((Poly φ' 0).hom.right.app (op U)).hom) (X' := MvPolynomial.X)
    (d₀ := (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (0 : Fin 2)).op).left.right.app (op U)).hom) (d₁ := (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (1 : Fin 2)).op).left.right.app (op U)).hom)
    (G := cocycleValue γ U) (h := homotopyValue H p)
    (ι := (ι.val.app (op U)).hom.toAddMonoidHom) (m := m U)
    (PolynomialStageFaces.zero_hom_C φ'.hom (op U))
    (PolynomialStageFaces.δ_zero_X φ'.hom (op U)) (PolynomialStageFaces.δ_one_X φ'.hom (op U))
    (cocycleValue_add γ U) (cocycleValue_faces γ hγ U) hinj (hm₀ U) (hker U) (hι U)
    h₁.1 h₂.1 h₁.2 h₂.2

include comm in
/-- A lift of the image of `b` can be corrected to the value of the diagonal at `b`. -/
private theorem exists_liftsAt_of_lift {γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M}
    {H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M}
    (hγ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 2 1 ≫ γ = 0) (d : M ⟶ N) (δ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 0 ⟶ N)
    (hd : γ ≫ d = ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 1 0 ≫ δ)
    (hH₀ : (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 0)) ≫ (moduleDirectImage g).map δ = H ≫ (moduleDirectImage g).map d)
    (ι : I ⟶ M) [Mono ι] (z : ι ≫ d = 0) (hex : (ShortComplex.mk ι d z).Exact)
    (m : ∀ U : D, I.val.obj (op U) → A'.obj.obj (op U))
    (hm : ∀ (U : D) t, φ'.hom.app (op U) (m U t) = 0)
    (hι : ∀ (U : D) (t : I.val.obj (op U)), ι.val.app (op U) t =
      cocycleValue γ U (MvPolynomial.X (MvPolynomial.C (m U t))) -
        cocycleValue γ U (MvPolynomial.X (MvPolynomial.C 0)))
    {V : C} {U : D} {p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)} {b : B.obj.obj (op V)} {a₀ : A'.obj.obj (op U)}
    (h₀ : φ'.hom.app (op U) a₀ =
      cotangentPulledBackRingSections g.geometric g.structureMap p b) :
    ∃ a', LiftsAt γ H p b a' := by
  have e₁ := map_cocycleValue γ d δ hd U (MvPolynomial.X (MvPolynomial.C a₀))
  have f₀ := (congrArg (cotangentSheafGenerator φ' 0 U)
    (PolynomialStageFaces.δ_zero_X φ'.hom (op U) (MvPolynomial.C a₀))).trans
      (GeneratorSections.generator_C φ' U a₀)
  have f₁ := congrArg (cotangentSheafGenerator φ' 0 U)
    ((PolynomialStageFaces.δ_one_X φ'.hom (op U) (MvPolynomial.C a₀)).trans
      (congrArg MvPolynomial.X
        ((PolynomialStageFaces.zero_hom_C φ'.hom (op U) a₀).trans h₀)))
  have e₂ := e₁.trans (congrArg₂ (· - ·)
    ((congrArg (δ.val.app (op U)) f₀).trans (map_zero (δ.val.app (op U)).hom))
    (congrArg (δ.val.app (op U)) f₁))
  have e₃ := (map_homotopyValue comm d δ H hH₀ p (MvPolynomial.X b)).trans
    (congrArg (fun y => δ.val.app (op U) (cotangentSheafGenerator φ' 0 U y))
      (stageValue_X p b))
  have e₄ : d.val.app (op U) (cocycleValue γ U (MvPolynomial.X (MvPolynomial.C a₀)) +
      homotopyValue H p (MvPolynomial.X b)) = 0 := by
    refine (map_add (d.val.app (op U)).hom _ _).trans ((congrArg₂ (· + ·) e₂ e₃).trans ?_)
    rw [zero_sub]
    exact neg_add_cancel _
  obtain ⟨a', ha', h'⟩ := CocycleAlgebra.exists_lift (φ' := (φ'.hom.app (op U)).hom)
    (β := cotangentPulledBackRingSections g.geometric g.structureMap p)
    (c' := ((Poly φ' 0).left.hom.app (op U)).hom) (x' := MvPolynomial.X) (x := MvPolynomial.X)
    (ε' := ((Poly φ' 0).hom.right.app (op U)).hom) (X' := MvPolynomial.X)
    (d₀ := (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (0 : Fin 2)).op).left.right.app (op U)).hom)
    (d₁ := (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ')).map
      (SimplexCategory.δ (1 : Fin 2)).op).left.right.app (op U)).hom)
    (G := cocycleValue γ U) (h := homotopyValue H p)
    (ι := (ι.val.app (op U)).hom.toAddMonoidHom) (d := (d.val.app (op U)).hom.toAddMonoidHom)
    (m := m U)
    (PolynomialStageFaces.zero_hom_C φ'.hom (op U))
    (PolynomialStageFaces.δ_zero_X φ'.hom (op U)) (PolynomialStageFaces.δ_one_X φ'.hom (op U))
    (cocycleValue_add γ U) (cocycleValue_faces γ hγ U)
    (fun e he => (existsUnique_section_of_exact ι d z hex U e he).exists) (hm U) (hι U) h₀ e₄
  exact ⟨a', ha', h'⟩

/-- The value of the diagonal exists as soon as it exists locally and is unique. -/
private theorem exists_liftsAt_of_locally (hsurj : Sheaf.IsLocallySurjective φ')
    {γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M} {H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M} {V : C}
    {b : B.obj.obj (op V)}
    (hun : ∀ {U : D} {p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)} {a₁ a₂ : A'.obj.obj (op U)},
      LiftsAt γ H p b a₁ → LiftsAt γ H p b a₂ → a₁ = a₂)
    (hex : ∀ {U : D} {p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)} {a₀ : A'.obj.obj (op U)},
      φ'.hom.app (op U) a₀ = cotangentPulledBackRingSections g.geometric g.structureMap p b →
        ∃ a', LiftsAt γ H p b a')
    {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) : ∃ a', LiftsAt γ H p b a' := by
  have : Presheaf.IsLocallySurjective K φ'.hom := hsurj
  let S := Presheaf.imageSieve φ'.hom
    (cotangentPulledBackRingSections g.geometric g.structureMap p b)
  have hS : S ∈ K U := Presheaf.imageSieve_mem K φ'.hom _
  let T := g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
  obtain ⟨y, hy⟩ := exists_section_of_locally_existsUnique
    ((sheafCompose K (forget CommRingCat.{w})).obj A') (U := U)
    (fun U' f y => LiftsAt γ H (T.obj.map f.op p) b y)
    (fun U' U'' f k y h => by
      have h' := liftsAt_restrict k h
      have e : T.obj.map k.op (T.obj.map f.op p) = T.obj.map (k ≫ f).op p :=
        (ConcreteCategory.congr_hom (T.obj.map_comp f.op k.op) p).symm
      exact (congrArg (fun q => LiftsAt γ H q b (A'.obj.map k.op y)) e).mp h')
    (fun U' f y y' h h' => hun h h') S hS
    (fun U' f ⟨t, ht⟩ => hex (a₀ := t)
      (ht.trans (pulledBack_point_map g.geometric g.structureMap f p b).symm))
  refine ⟨y, ?_, ?_⟩
  · refine section_ext_of_sieve ((sheafCompose K (forget CommRingCat.{w})).obj B') S hS _ _
      (fun U' f hf => ?_)
    exact (NatTrans.naturality_apply φ'.hom f.op y).symm.trans
      ((hy f hf).1.trans (pulledBack_point_map g.geometric g.structureMap f p b))
  · refine section_ext_of_sieve ((SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) S hS _ _ (fun U' f hf => ?_)
    exact (value_restrict γ H f p b y).symm.trans
      ((hy f hf).2.trans (map_zero (M.val.map f.op).hom).symm)

/-- A family of uniquely determined values stable under sums, products and constants gives ring
maps. -/
private theorem exists_ringHom_of_unique {R S : Type*} [CommRing R] [CommRing S]
    (P : R → S → Prop) (hun : ∀ {x y y'}, P x y → P x y' → y = y') (hex : ∀ x, ∃ y, P x y)
    (h₀ : P 0 0) (h₁ : P 1 1) (ha : ∀ {x x' y y'}, P x y → P x' y' → P (x + x') (y + y'))
    (hm : ∀ {x x' y y'}, P x y → P x' y' → P (x * x') (y * y')) :
    ∃ f : R →+* S, ∀ x, P x (f x) := by
  choose f hf using hex
  exact ⟨{ toFun := f
           map_one' := hun (hf 1) h₁
           map_zero' := hun (hf 0) h₀
           map_mul' := fun x y => hun (hf _) (hm (hf x) (hf y))
           map_add' := fun x y => hun (hf _) (ha (hf x) (hf y)) }, hf⟩

/-- **A null-homotopy gives a diagonal.** In a square of sheaves of rings `A ⟶ B`, `A' ⟶ B'`
with `A' ⟶ B'` locally surjective, let `γ` be a cocycle on the cotangent complex of `A' ⟶ B'`
whose class detects the kernel `I` of `A' ⟶ B'`. If the pullback of `γ` to the cotangent complex
of `A ⟶ B` is the boundary of a map `H`, the square has a diagonal `B ⟶ A'`. -/
theorem exists_diagonal_of_nullhomotopy (hsurj : Sheaf.IsLocallySurjective φ')
    (γ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 1 ⟶ M) (δ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).X 0 ⟶ N) (d : M ⟶ N) (H : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).X 0 ⟶ (moduleDirectImage g).obj M)
    (hγ : ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 2 1 ≫ γ = 0) (hd : γ ≫ d = ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B'))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ')).d 1 0 ≫ δ)
    (hH₁ : (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 1)) ≫ (moduleDirectImage g).map γ = ((AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj
        (cotangentSimplicialModuleOfSheafMap.{w} φ)).d 1 0 ≫ H)
    (hH₀ : (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 0)) ≫ (moduleDirectImage g).map δ = H ≫ (moduleDirectImage g).map d)
    (ι : I ⟶ M) [Mono ι] (z : ι ≫ d = 0) (hex : (ShortComplex.mk ι d z).Exact)
    (m : ∀ U : D, I.val.obj (op U) → A'.obj.obj (op U)) (hm₀ : ∀ U, m U 0 = 0)
    (hm : ∀ (U : D) t, φ'.hom.app (op U) (m U t) = 0)
    (hker : ∀ (U : D) (j : A'.obj.obj (op U)), φ'.hom.app (op U) j = 0 → ∃ t, m U t = j)
    (hι : ∀ (U : D) (t : I.val.obj (op U)), ι.val.app (op U) t =
      cocycleValue γ U (MvPolynomial.X (MvPolynomial.C (m U t))) -
        cocycleValue γ U (MvPolynomial.X (MvPolynomial.C 0))) :
    ∃ s : (ringedInverseImage g.geometric).obj B ⟶ A',
      (ringedInverseImage g.geometric).map φ ≫ s = a ∧ s ≫ φ' = g.structureMap := by
  have hun : ∀ {V : C} {b : B.obj.obj (op V)} {U : D} {p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)}
      {a₁ a₂ : A'.obj.obj (op U)}, LiftsAt γ H p b a₁ → LiftsAt γ H p b a₂ → a₁ = a₂ :=
    fun h₁ h₂ => liftsAt_unique hγ ι m hm₀ hker hι h₁ h₂
  have hr : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)), ∃ r : B.obj.obj (op V) →+* A'.obj.obj (op U),
      ∀ b, LiftsAt γ H p b (r b) := fun V U p => by
    refine exists_ringHom_of_unique (LiftsAt γ H p) (fun h₁ h₂ => hun h₁ h₂)
      (fun b => exists_liftsAt_of_locally hsurj (fun h₁ h₂ => hun h₁ h₂)
        (fun h => exists_liftsAt_of_lift comm hγ d δ hd hH₀ ι z hex m hm hι h) p) ?_ ?_
      (fun h₁ h₂ => liftsAt_add comm hγ hH₁ h₁ h₂) (fun h₁ h₂ => liftsAt_mul comm hγ hH₁ h₁ h₂)
    · have h := liftsAt_const comm hH₁ p 0
      rwa [map_zero, map_zero] at h
    · have h := liftsAt_const comm hH₁ p 1
      rwa [map_one, map_one] at h
  choose r hr using hr
  obtain ⟨s, hs⟩ := exists_ringedInverseImage_hom_of_sections g.geometric r
    (fun V U U' f p x => hun (hr V U' _ x) (liftsAt_restrict f (hr V U p x)))
    (fun V V' v U p x => hun (hr V' U p _) (liftsAt_section v (hr V U _ x)))
  refine ⟨s, ?_, ?_⟩
  · refine ringedInverseImage_hom_ext_sections g.geometric (fun V U p x => ?_)
    refine (RingHom.congr_fun
      (cotangentPulledBackRingSections_precomp g.geometric φ s V U p) x).trans ?_
    exact (hs V U p _).trans (hun (hr V U p _) (liftsAt_const comm hH₁ p x))
  · refine ringedInverseImage_hom_ext_sections g.geometric (fun V U p x => ?_)
    refine (cotangentPulledBackRingSections_comp g.geometric s φ' V U p x).trans ?_
    exact (congrArg (φ'.hom.app (op U)) (hs V U p x)).trans (hr V U p x).1

end Lift

end HodgeAtoms.Stack.CocycleSections
