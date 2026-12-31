module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.quotientSnoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.traceUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.affineComp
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

/-- The composition of Koszul classes for maps that are already placed in the degrees of the affine
Koszul condition. -/
theorem isSchemeAffineKoszulTrace_comp_shifted {Z C P : Scheme.{u}} (s : Z ⟶ C) (i : C ⟶ P) [IsClosedImmersion s] [IsClosedImmersion i] (L : C.Modules) (T : P.Modules)
    {c : ℕ} (hd : 1 + (-1 - ((c + 1 : ℕ) : ℤ)) = -1 - (c : ℤ))
    (ρ : R[s].obj ((D[Z, -1]).obj (SheafOfModules.unit Z.ringCatSheaf)) ⟶
      (D[C, -1 - ((1 : ℕ) : ℤ)]).obj L)
    (κ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, -1 - (c : ℤ)]).obj T)
    {A : Type u} [CommRing A] (r : Fin c → A) (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : V[A, r] ⟶ C) [IsOpenImmersion k] (sq : IsPullback k quot[A, r] i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (T₁ : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) (t : A)
    (hκ : IsSchemeAffineKoszulTrace i L T κ r a k sq
      (ℓ ≪≫ tildeSelfULift _) T₁)
    (k₀ : V[(A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))), (fun _ : Fin 1 =>
      Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) t)] ⟶ Z)
    (sq₀ : IsPullback k₀ quot[(A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))),
      (fun _ : Fin 1 => Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) t)]
        s k)
    (hρ : IsSchemeAffineKoszulTrace s (SheafOfModules.unit Z.ringCatSheaf) L (c := 1) ρ (fun _ : Fin 1 =>
      Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) t) k k₀ sq₀
        (structureSheafFrame k₀) ℓ)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (Fin.snoc r t : Fin (c + 1) → A)))
    (k₁ : V[A, (Fin.snoc r t : Fin (c + 1) → A)] ⟶ Z)
    (sq₁ : IsPullback k₁ quot[A, (Fin.snoc r t : Fin (c + 1) → A)] (s ≫ i) a) :
    IsSchemeAffineKoszulTrace (s ≫ i) (SheafOfModules.unit Z.ringCatSheaf) T (c := c + 1)
      ((derivedPushforwardCompIso (s ≫ i) s i rfl).hom.app _ ≫ R[i].map ρ ≫
        shiftedPushforwardMap i (show 1 + (-1 - ((1 : ℕ) : ℤ)) = -1 by norm_num) hd κ) (Fin.snoc r t) a k₁ sq₁
        (structureSheafFrame k₁) T₁ := by
  rw [tildeSelfULift_eq] at hκ
  obtain ⟨hmκ, σκ, κ', hσκ, hκ', eκ⟩ := (isSchemeAffineKoszulTrace_iff_unit i L T κ r a k sq _ T₁).mp hκ
  obtain ⟨hmρ, σρ, ρ', hσρ, hρ', eρ⟩ := (isSchemeAffineKoszulTrace_iff_unit s _ L _ _ k k₀ sq₀ _ ℓ).mp hρ
  refine (isSchemeAffineKoszulTrace_iff_unit _ _ _ _ _ _ _ _ _ _).mpr ?_
  have hm₁ := isIso_affineBaseChangeMap_functor (s ≫ i) (SheafOfModules.unit Z.ringCatSheaf)
    (Fin.snoc r t : Fin (c + 1) → A) a k₁ sq₁ (structureSheafFrame k₁)
  obtain ⟨e, he⟩ := exists_quotientSnocEquiv r t
  let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let φ := Ideal.Quotient.mk I
  let I₀ := Ideal.span (Set.range (dotProductEquiv (A ⧸ I) (Fin 1) (fun _ => φ t)))
  let ψ := Ideal.Quotient.mk I₀
  let I' := Ideal.span (Set.range (dotProductEquiv A (Fin (c + 1)) (Fin.snoc r t : Fin (c + 1) → A)))
  let χ := Ideal.Quotient.mk I'
  let w := Spec.map (CommRingCat.ofHom (e : ((A ⧸ I) ⧸ I₀) →+* (A ⧸ I')))
  have hχ : (e : ((A ⧸ I) ⧸ I₀) →+* (A ⧸ I')).comp (ψ.comp φ) = χ := RingHom.ext he
  have hw : w ≫ Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom χ) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hχ]
  have hwi : IsIso w := inferInstanceAs (IsIso (Spec.map (e.toCommRingCatIso.hom)))
  have hk : w ≫ k₀ = k₁ := by
    have e₁ := sq₀.w
    have e₂ := sq.w
    have e₃ := sq₁.w
    refine (cancel_mono (s ≫ i)).mp (Eq.trans ?_ e₃.symm)
    refine Eq.trans ?_ (congrArg (· ≫ a) hw)
    simp only [Category.assoc]
    refine congrArg (fun q => w ≫ q) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) e₁).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (fun q => _ ≫ q) e₂)
  let β : (ModuleCat.restrictScalars χ).obj (ModuleCat.of (A ⧸ I') (ULift.{u} (A ⧸ I'))) ⟶
      (ModuleCat.restrictScalars φ).obj ((ModuleCat.restrictScalars ψ).obj
        (ModuleCat.of ((A ⧸ I) ⧸ I₀) (ULift.{u} ((A ⧸ I) ⧸ I₀)))) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars φ).obj ((ModuleCat.restrictScalars ψ).obj
        (ModuleCat.of ((A ⧸ I) ⧸ I₀) (ULift.{u} ((A ⧸ I) ⧸ I₀)))))
      (X := (ModuleCat.restrictScalars χ).obj (ModuleCat.of (A ⧸ I') (ULift.{u} (A ⧸ I'))))
      { toFun := fun x => ULift.up (e.symm x.down)
        map_add' := fun x y => congrArg ULift.up (map_add e.symm x.down y.down)
        map_smul' := fun x y => congrArg ULift.up ((map_mul e.symm _ _).trans
          (congrArg (· * _) (e.symm_apply_eq.mpr (he x).symm))) }
  let ul : ModuleCat.of (A ⧸ I) (A ⧸ I) ⟶ ModuleCat.of (A ⧸ I) (ULift.{u} (A ⧸ I)) :=
    (ULift.moduleEquiv.toModuleIso : ModuleCat.of (A ⧸ I) (ULift.{u} (A ⧸ I)) ≅
      ModuleCat.of (A ⧸ I) (A ⧸ I)).inv
  have hσ' := IsKoszulTopEvaluation.comp_snoc r t hreg σκ σρ β
    ((ModuleCat.restrictScalars φ).map ul) hσκ (by simpa using hσρ)
    (fun x => congrArg ULift.up (e.symm_apply_eq.mpr (he x).symm)) (fun x => rfl)
  refine ⟨hm₁, _, _, hσ', IsIso.hom_inv_id_assoc _ _, ?_⟩
  exact affineDirectImageUnit_composite s i (by norm_num) hd ρ κ φ ψ χ e hχ a k k₀ k₁
    ⟨sq.w⟩ ⟨sq₀.w⟩ ⟨sq₁.w⟩ hw hk ℓ T₁ κ' hκ' σκ eκ ρ' hρ' σρ eρ β (fun x => rfl) _ hm₁
    (IsIso.hom_inv_id_assoc _ _)

/-- The Koszul class of a sequence `r` composed with the Koszul class of one more function `t` on the
closed subscheme cut out by `r` is the Koszul class of `r_1, …, r_c, t`. -/
theorem IsSchemeAffineKoszulTrace.comp {Z C P : Scheme.{u}} (s : Z ⟶ C) (i : C ⟶ P) (σ : Z ⟶ P)
    (hσ : s ≫ i = σ) [IsClosedImmersion s] [IsClosedImmersion i] (L : C.Modules) (T : P.Modules)
    {c : ℕ} {d : ℤ} (hd : 1 + (-1 - ((c + 1 : ℕ) : ℤ)) = d) (hd' : d = -1 - (c : ℤ))
    (ρ : R[s].obj (derivedStructureSheaf Z) ⟶ (D[C, -1]).obj L)
    (κ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, d]).obj T)
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ P) [IsOpenImmersion a]
    (k : V[A, r] ⟶ C) [IsOpenImmersion k] (sq : IsPullback k quot[A, r] i a)
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (T₁ : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) (t : A)
    (hκ : IsSchemeAffineKoszulTrace i L T
      (κ ≫ (eqToIso (congrArg (fun j : ℤ => (D[P, j]).obj T) hd')).hom) r a k sq
      (ℓ ≪≫ tildeSelfULift _) T₁)
    (k₀ : V[(A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))), (fun _ : Fin 1 =>
      Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) t)] ⟶ Z)
    (sq₀ : IsPullback k₀ quot[(A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))),
      (fun _ : Fin 1 => Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) t)]
        s k)
    (hρ : IsKoszulTraceDegreeZero s _ L (c := 1) (by norm_num) ρ (fun _ : Fin 1 =>
      Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) t) k k₀ sq₀
        (structureSheafFrame k₀) ℓ)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (Fin.snoc r t : Fin (c + 1) → A)))
    (k₁ : V[A, (Fin.snoc r t : Fin (c + 1) → A)] ⟶ Z)
    (sq₁ : IsPullback k₁ quot[A, (Fin.snoc r t : Fin (c + 1) → A)] σ a) :
    IsKoszulTraceDegreeZero σ _ T hd
      ((derivedPushforwardCompIso σ s i hσ).hom.app _ ≫ R[i].map ρ ≫ κ) (Fin.snoc r t) a k₁ sq₁
        (structureSheafFrame k₁) T₁ := by
  subst hd' hσ
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id] at hκ
  refine (isKoszulTraceDegreeZero_iff _ _ _ _ _ _ _ _ _ _ _).mpr ?_
  rw [shiftedPushforwardMap_comp s i (s ≫ i) rfl (b' := -1 - ((1 : ℕ) : ℤ)) (by omega)
    (by norm_num) hd ρ κ]
  exact isSchemeAffineKoszulTrace_comp_shifted s i L T hd _ κ r a k sq ℓ T₁ t hκ k₀ sq₀
    ((isKoszulTraceDegreeZero_iff _ _ _ _ _ _ _ _ _ _ _).mp hρ) hreg k₁ sq₁

end HodgeAtoms
