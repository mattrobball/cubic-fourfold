module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_of_parametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_reparametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_basechange_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.fiber_homology_equality.projective_line_fiber_class"]
theorem projectiveLineFiberClass
    (Y S : Over B) (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S)
    (g : Over.mk (ProjectiveSpace.toBase (Fin 2) B) ⟶ Y)
    (e : ℙ(Fin 2; B) ≅ ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.curve.total)
    (heBase : e.hom ≫ ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.curve.toBase =
      ProjectiveSpace.toBase (Fin 2) B)
    (heMap : e.hom ≫ ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.map ≫
      pullback.fst Y.hom (𝟙 B) = g.left) :
    complexFiberClass Y S n ξ s =
      stableMapHomologyClass Y Unit (fun _ => Point.continuousMap g) := by
  -- The pulled curve is the scheme-theoretic fiber of the original curve.
  have hToBase :
      ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.curve.toBase =
        pullback.snd ξ.of.obj.curve.toBase s.left := rfl
  have hTotal :
      ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.curve.total =
        (pullback ξ.of.obj.curve.toBase s.left : Scheme) := rfl
  -- The fiber class is the component sum of the normalized component maps.
  obtain ⟨p₀⟩ := complexFiberParametrization_nonempty Y n ξ s
  rw [complexFiberClass_eq_of_parametrization Y S n ξ s p₀]
  -- The fiber is isomorphic to P^1 over C, so that sum is the class of g
  -- up to reindexing and an automorphism of P^1.
  have hReparam :
      ∃ (eComp : complexFiberComponents Y n ξ s ≃ Unit)
        (a : complexFiberComponents Y n ξ s → (P ≅ P)),
        ∀ v, complexFiberFamilyOf Y n ξ s p₀ v = (a v).hom ≫ g := by
    let D : Scheme := pullback ξ.of.obj.curve.toBase s.left
    let q : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ⟶ ℙ(Fin 2; B) :=
      pullback.lift (Proj.projToSpec (Fin 2) ℂ) (Proj.projMap (Fin 2) (ULift.{0} ℤ) ℂ)
        (by apply terminal.hom_ext)
    have : IsIso q := polynomialProjectiveLineBaseChange_isIso
    have : IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) :=
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 1).1
    have : IrreducibleSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) :=
      inferInstance
    have : IrreducibleSpace ℙ(Fin 2; B) :=
      ObjectProperty.prop_of_iso (fun X : Scheme => IrreducibleSpace X) (asIso q) inferInstance
    have eD : ℙ(Fin 2; B) ≅ D := e
    have : IrreducibleSpace D :=
      ObjectProperty.prop_of_iso (fun X : Scheme => IrreducibleSpace X) eD inferInstance
    have hcomp : irreducibleComponents D = {Set.univ} := irreducibleComponents_eq_singleton
    unfold complexFiberComponents
    let eComp : {Z : Set D // Z ∈ irreducibleComponents D} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨Set.univ, by
          rw [hcomp]
          exact Set.mem_singleton _⟩
        left_inv := fun v => by
          apply Subtype.ext
          have hv : v.1 ∈ ({Set.univ} : Set (Set D)) := by
            rw [← hcomp]
            exact v.2
          exact hv.symm
        right_inv := fun _ => rfl }
    suffices hmap : ∀ v, ∃ a : P ≅ P, complexFiberFamilyOf Y n ξ s p₀ v = a.hom ≫ g by
      exact ⟨eComp, fun v => (hmap v).choose, fun v => (hmap v).choose_spec⟩
    let η := (Stack.markedMapPull Y.hom n s).obj ξ
    let C := Over.mk η.of.obj.curve.toBase
    let fmap : C ⟶ Y := Over.homMk (η.of.obj.map ≫ pullback.fst Y.hom (𝟙 B)) (by
      rw [Category.assoc, pullback.condition, Category.comp_id]
      exact η.of.obj.w)
    have hFst : e.hom ≫ fmap.left = g.left := by
      simpa [fmap] using heMap
    have glue (φ : ℙ(Fin 2; B) ⟶ D)
        (hφ : φ ≫ η.of.obj.curve.toBase = ProjectiveSpace.toBase (Fin 2) B)
        (hIso : IsIso φ) :
        ∃ a : P ≅ P, Over.homMk φ hφ ≫ fmap = a.hom ≫ g := by
      let φinv : D ⟶ ℙ(Fin 2; B) := Classical.choose hIso.out
      have hφinvHom : φ ≫ φinv = 𝟙 _ := (Classical.choose_spec hIso.out).1
      have hφinvInv : φinv ≫ φ = 𝟙 _ := (Classical.choose_spec hIso.out).2
      have hw : (φ ≫ e.inv) ≫ ProjectiveSpace.toBase (Fin 2) B =
          ProjectiveSpace.toBase (Fin 2) B := by
        set_option backward.isDefEq.respectTransparency false in
        conv_lhs => rw [← heBase, Category.assoc, e.inv_hom_id_assoc]
        exact hφ
      let aφ : ℙ(Fin 2; B) ≅ ℙ(Fin 2; B) :=
        { hom := φ ≫ e.inv
          inv := e.hom ≫ φinv
          hom_inv_id := by
            set_option backward.isDefEq.respectTransparency false in
            rw [Category.assoc, e.inv_hom_id_assoc, hφinvHom]
          inv_hom_id := by
            set_option backward.isDefEq.respectTransparency false in
            rw [Category.assoc, show φinv ≫ φ ≫ e.inv = e.inv from by
              rw [← Category.assoc, hφinvInv, Category.id_comp], e.hom_inv_id] }
      refine ⟨Over.isoMk aφ hw, ?_⟩
      apply CommaMorphism.ext
      · set_option backward.isDefEq.respectTransparency false in
        change φ ≫ fmap.left = aφ.hom ≫ g.left
        set_option backward.isDefEq.respectTransparency false in
        rw [← hFst, Category.assoc, e.inv_hom_id_assoc]
      · rfl
    -- The fiber is P^1 over C, so its normalization map is an isomorphism
    -- and the normalization has one component.
    let π := ξ.of.obj.curve.toBase
    let s₀ : B ⟶ S.left := s.left
    let ρ : D ⟶ B := pullback.snd π s₀
    have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
    have : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s₀))
    have : IsProper ρ := inferInstance
    have hn := prestableFamily_geometricFiber_nodal π ℂ s₀
    have : IsReduced D := hn.1
    have hGeom := finite_normalization_geometry ℂ D ρ hn.2.1 (by
      intro x hx _ A hA
      subst A
      exact hn.2.2 x hx)
    let g₀ := Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    have : QuasiCompact g₀ := hGeom.2.2.2.choose
    have : QuasiSeparated g₀ := hGeom.2.2.2.choose_spec.choose
    let N₀ := g₀.normalization
    have : IsNoetherian N₀ := hGeom.2.2.2.choose_spec.choose_spec.choose
    let ν₀ : N₀ ⟶ D := g₀.fromNormalization
    have hIsoRestrict : IsIso (morphismRestrict ν₀ ρ.smoothLocus) :=
      hGeom.2.2.2.choose_spec.choose_spec.choose_spec.2.2.2.1
    have hSmoothFiber : SmoothOfRelativeDimension 1 ρ := by
      have hEq : e.hom ≫ pullback.snd ξ.of.obj.curve.toBase s.left =
          ProjectiveSpace.toBase (Fin 2) B := by
        rw [← hToBase]
        exact heBase
      have hcomp : SmoothOfRelativeDimension 1 (e.hom ≫ ρ) := by
        set_option backward.isDefEq.respectTransparency false in
        change SmoothOfRelativeDimension 1
          (e.hom ≫ pullback.snd ξ.of.obj.curve.toBase s.left)
        rw [hEq]
        exact projective_space_smooth_relative_dimension 1
      have hcancel : SmoothOfRelativeDimension (0 + 1) (e.inv ≫ e.hom ≫ ρ) := inferInstance
      set_option backward.isDefEq.respectTransparency false in
      simpa [Category.assoc, e.inv_hom_id_assoc] using hcancel
    have hLocus : ρ.smoothLocus = ⊤ := by
      have : Smooth ρ := SmoothOfRelativeDimension.smooth (n := 1) (f := ρ)
      exact ρ.smoothLocus_eq_top
    have hIsoTop : IsIso (ν₀ ∣_ ⊤) := by
      set_option backward.isDefEq.respectTransparency false in
      rw [← hLocus]
      exact hIsoRestrict
    have hSq : (⊤ : N₀.Opens).ι ≫ ν₀ = ν₀ ∣_ ⊤ ≫ (⊤ : D.Opens).ι := by
      set_option backward.isDefEq.respectTransparency false in
      simp [morphismRestrict_ι]
    have hιN : IsIso (⊤ : N₀.Opens).ι := N₀.topIso.isIso_hom
    have hιD : IsIso (⊤ : D.Opens).ι := D.topIso.isIso_hom
    have hComp : IsIso ((⊤ : N₀.Opens).ι ≫ ν₀) := by
      set_option backward.isDefEq.respectTransparency false in
      rw [hSq]
      exact IsIso.comp_isIso' hIsoTop hιD
    have hNu₀ : IsIso ν₀ :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ (⊤ : N₀.Opens).ι ν₀ hιN hComp
    let gDesc := D.fromGenericPointScheme
    have hGeomG := generic_point_normalization_geometry ℂ D ρ hn.2.1
    have : QuasiCompact gDesc := hGeomG.choose
    have : QuasiSeparated gDesc := hGeomG.choose_spec.choose
    obtain ⟨φ, hφ⟩ := exists_fromGenericPointScheme_normalization_iso D
    let Nsch := gDesc.normalization
    have : IsNoetherian Nsch := hGeomG.choose_spec.choose_spec.choose
    let ν : Nsch ⟶ D := gDesc.fromNormalization
    have hNu : IsIso ν := by
      have hν : φ.hom ≫ ν₀ = ν := hφ
      rw [← hν]
      infer_instance
    have hIrrN : IrreducibleSpace Nsch :=
      ObjectProperty.prop_of_iso (fun X : Scheme => IrreducibleSpace X) (asIso ν).symm inferInstance
    intro v
    let ιv := (Nsch.irreducibleComponentOpen (p₀.component v)).ι
    let φ : ℙ(Fin 2; B) ⟶ D := (p₀.iso v).hom ≫ ιv ≫ ν
    have hφ : φ ≫ η.of.obj.curve.toBase = ProjectiveSpace.toBase (Fin 2) B :=
      ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans (p₀.iso_over v)
    have hφIso : IsIso φ := by
      refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ?_ hNu)
      have : IrreducibleSpace Nsch := hIrrN
      change IsIso (Nsch.irreducibleComponentOpen (p₀.component v)).ι
      rw [Scheme.irreducibleComponentOpen_eq_top]
      · exact Nsch.topIso.isIso_hom
      · exact p₀.component_mem v
    obtain ⟨a, ha⟩ := glue φ hφ hφIso
    refine ⟨a, ?_⟩
    rw [← ha]
    apply Over.OverMorphism.ext
    rw [complexFiberFamilyOf_left, Over.comp_left]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
  obtain ⟨eComp, a, h⟩ := hReparam
  exact stableMapHomologyClass_reparametrization Y
    (complexFiberFamilyOf Y n ξ s p₀) (fun _ => g) eComp a h

end HodgeAtoms
