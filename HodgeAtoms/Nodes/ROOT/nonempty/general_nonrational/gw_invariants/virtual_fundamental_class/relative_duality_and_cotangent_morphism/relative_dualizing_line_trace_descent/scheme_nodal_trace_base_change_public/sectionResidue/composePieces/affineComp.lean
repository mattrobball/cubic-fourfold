module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.chase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.quotientSnoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.pasteFrame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.baseChangeShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitNatural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.compositeBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.frameChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIsoOpenImmersion

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- The composite of two maps out of direct images on an affine chart. If `κ` is given on `Spec A` by the
map of modules `σκ`, and the shift of `ρ` on `Spec B` by `σρ`, then the shift of the composite is given
on `Spec A` by the composite of `σρ`, restricted to `A`, and the shift of `σκ`. -/
theorem affineDirectImageUnit_composite {Z C P : Scheme.{u}} (s : Z ⟶ C) (i : C ⟶ P)
    {L : C.Modules} {T : P.Modules} {n n' l : ℤ} (hl : 1 + l = -1) (hn : 1 + n' = n)
    (ρ : R[s].obj ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)) ⟶ (D[C, l]).obj L)
    (κ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, n]).obj T)
    {A B B₀ B' : Type u} [CommRing A] [CommRing B] [CommRing B₀] [CommRing B']
    (φ : A →+* B) (ψ : B →+* B₀) (χ : A →+* B') (e : B₀ ≃+* B')
    (he : (e : B₀ →+* B').comp (ψ.comp φ) = χ)
    (a : Spec (CommRingCat.of A) ⟶ P) (k : Spec (CommRingCat.of B) ⟶ C)
    (k₀ : Spec (CommRingCat.of B₀) ⟶ Z) (k₁ : Spec (CommRingCat.of B') ⟶ Z)
    (sq : CommSq k (Spec.map (CommRingCat.ofHom φ)) i a)
    (sq₀ : CommSq k₀ (Spec.map (CommRingCat.ofHom ψ)) s k)
    (sq₁ : CommSq k₁ (Spec.map (CommRingCat.ofHom χ)) (s ≫ i) a)
    (hw : Spec.map (CommRingCat.ofHom (e : B₀ →+* B')) ≫ Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom χ))
    (hk : Spec.map (CommRingCat.ofHom (e : B₀ →+* B')) ≫ k₀ = k₁)
    {N : ModuleCat.{u} A} (ℓ : (pullback k).obj L ≅ (tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B B))
    (T₁ : (pullback a).obj T ≅ (tilde.functor (CommRingCat.of A)).obj N)
    (κ' : R[Spec.map (CommRingCat.ofHom φ)].obj ((D[Spec (CommRingCat.of B), -1]).obj
      ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B)))) ⟶
      (D[Spec (CommRingCat.of A), n]).obj ((tilde.functor (CommRingCat.of A)).obj N))
    (hκ' : directImageBaseChange i (Spec.map (CommRingCat.ofHom φ)) a k sq (-1)
        (ℓ ≪≫ (tilde.functor (CommRingCat.of B)).mapIso
          (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm) ≫ κ' =
      L[a].map κ ≫ isSchemeAffinePullSingle a n T₁)
    (σκ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        ((ModuleCat.restrictScalars φ).obj (ModuleCat.of B (ULift.{u} B))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj N)
    (eκ : affineDirectImageUnit φ (-1) (ModuleCat.of B (ULift.{u} B)) ≫ κ' = tildeDerivedMap σκ)
    (ρ' : R[Spec.map (CommRingCat.ofHom ψ)].obj ((D[Spec (CommRingCat.of B₀), -1]).obj
      ((tilde.functor (CommRingCat.of B₀)).obj (ModuleCat.of B₀ (ULift.{u} B₀)))) ⟶
      (D[Spec (CommRingCat.of B), l]).obj ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B B)))
    (hρ' : directImageBaseChange s (Spec.map (CommRingCat.ofHom ψ)) k k₀ sq₀ (-1)
        (N := (tilde.functor (CommRingCat.of B₀)).obj (ModuleCat.of B₀ (ULift.{u} B₀)))
        (structureSheafFrame k₀) ≫ ρ' =
      L[k].map ρ ≫ isSchemeAffinePullSingle k l ℓ)
    (σρ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) (-1)).obj
        ((ModuleCat.restrictScalars ψ).obj (ModuleCat.of B₀ (ULift.{u} B₀))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) l).obj (ModuleCat.of B B))
    (eρ : affineDirectImageUnit ψ (-1) (ModuleCat.of B₀ (ULift.{u} B₀)) ≫ ρ' = tildeDerivedMap σρ)
    (β : (ModuleCat.restrictScalars χ).obj (ModuleCat.of B' (ULift.{u} B')) ⟶
      (ModuleCat.restrictScalars φ).obj ((ModuleCat.restrictScalars ψ).obj
        (ModuleCat.of B₀ (ULift.{u} B₀))))
    (hβ : ∀ x : B', β.hom (ULift.up x : ULift.{u} B') = (ULift.up (e.symm x) : ULift.{u} B₀))
    (τ' : R[Spec.map (CommRingCat.ofHom χ)].obj ((D[Spec (CommRingCat.of B'), -1]).obj
      ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))) ⟶
      (D[Spec (CommRingCat.of A), n']).obj ((tilde.functor (CommRingCat.of A)).obj N))
    (hm₁ : IsIso (directImageBaseChange (s ≫ i) (Spec.map (CommRingCat.ofHom χ)) a k₁ sq₁ (-1)
        (N := (tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))
        (structureSheafFrame k₁)))
    (hτ' : directImageBaseChange (s ≫ i) (Spec.map (CommRingCat.ofHom χ)) a k₁ sq₁ (-1)
        (N := (tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))
        (structureSheafFrame k₁) ≫ τ' =
      L[a].map ((derivedPushforwardCompIso (s ≫ i) s i rfl).hom.app _ ≫ R[i].map ρ ≫
        shiftedPushforwardMap i hl hn κ) ≫
        isSchemeAffinePullSingle a n' T₁) :
    affineDirectImageUnit χ (-1) (ModuleCat.of B' (ULift.{u} B')) ≫ τ' =
      tildeDerivedMap ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map β ≫
        ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor (-1)).inv.app _ ≫
        (ModuleCat.restrictScalars φ).mapDerivedCategory.map σρ ≫
        ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor l).hom.app _ ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) l).map
          ((ModuleCat.restrictScalars φ).map
            (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv) ≫
        shiftedSingleMap hl hn σκ) := by
  have hwi : IsIso (Spec.map (CommRingCat.ofHom (e : B₀ →+* B'))) := inferInstanceAs (IsIso (Spec.map (e.toCommRingCatIso.hom)))
  have hsq : CommSq k₀ (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ)) (s ≫ i) a :=
    ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) sq₀.w).trans ((Category.assoc _ _ _).trans
      ((congrArg (fun q => _ ≫ q) sq.w).trans (Category.assoc _ _ _).symm)))⟩
  have h1 := shiftedPushforwardMap_baseChange i (Spec.map (CommRingCat.ofHom φ)) a k sq
    (ℓ ≪≫ (tilde.functor (CommRingCat.of B)).mapIso
      (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm)
    T₁ (m := -1) (m' := l) hl hn κ κ' hκ'
  rw [directImageBaseChange_eq, isSchemeAffinePullSingle_trans] at h1
  have h2 := directImageBaseChange_comp (s ≫ i) s i rfl
    (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ))
    (Spec.map (CommRingCat.ofHom ψ)) (Spec.map (CommRingCat.ofHom φ)) rfl a k k₀ hsq sq₀ sq (-1)
    (N := (tilde.functor (CommRingCat.of B₀)).obj (ModuleCat.of B₀ (ULift.{u} B₀)))
    (structureSheafFrame k₀)
  obtain ⟨hδ, hm⟩ := directImageReindex_baseChange (s ≫ i) a (Spec.map (CommRingCat.ofHom (e : B₀ →+* B'))) (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ))
    (Spec.map (CommRingCat.ofHom χ)) hw k₀ k₁ hk hsq sq₁
  have h3 := affineDirectImageUnit_comp φ ψ χ e he β hβ hw
  have h5 := affineDirectImageUnit_shift φ (M := ModuleCat.of B (ULift.{u} B))
    hl hn σκ κ' eκ
  have h6 := affineDirectImageUnit_natural φ
    (σρ ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} B) l).map
      (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv)
  rw [restrictScalars_mapDerived_single_comp] at h6
  rw [tildeDerivedMap_comp, tildeDerivedMap_single] at h6
  have h8 := comp_eq_of_comp_eq h6 h5
  have h9 := koszulTraceComposite_functor_chase L[a] R[i] R[Spec.map (CommRingCat.ofHom φ)] L[k]
    (derivedPushforwardBaseChange i (Spec.map (CommRingCat.ofHom φ)) a k sq) R[s] R[s ≫ i]
    (derivedPushforwardCompIso (s ≫ i) s i rfl) R[Spec.map (CommRingCat.ofHom ψ)]
    R[Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ)]
    (derivedPushforwardCompIso _ (Spec.map (CommRingCat.ofHom ψ)) (Spec.map (CommRingCat.ofHom φ)) rfl)
    R[Spec.map (CommRingCat.ofHom χ)] _ _ _ ρ _ _ _ _ _ ρ' _ hδ hm₁ τ' _ _ _ _ _ _ h1 hρ' h2 hm hτ'
    h3 eρ h8
  refine h9.trans ?_
  rw [← tildeDerivedMap_comp, ← tildeDerivedMap_single, ← tildeDerivedMap_comp]
  simp only [Category.assoc]

end HodgeAtoms
