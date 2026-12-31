module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import StacksFrontier.AlgebraicGeometry.DeRham.Gysin.CohomologyPullbackShift

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- An equation after a fully faithful functor, through isomorphisms at both ends, comes from an
equation before the functor. -/
theorem map_comp_eq_iff_exists_preimage {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    [F.Full] [F.Faithful] {K M T : A} {M' T' : B} (x : K ⟶ M) (q : K ⟶ T) (b : F.obj M ≅ M')
    (e : F.obj T ≅ T') (σ : M' ⟶ T') :
    F.map x ≫ b.hom ≫ σ = F.map q ≫ e.hom ↔
      ∃ σ₀ : M ⟶ T, x ≫ σ₀ = q ∧ b.inv ≫ F.map σ₀ ≫ e.hom = σ := by
  constructor
  · intro h
    refine ⟨F.preimage (b.hom ≫ σ ≫ e.inv), F.map_injective ?_, ?_⟩
    · rw [F.map_comp, F.map_preimage, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
    · rw [F.map_preimage]; simp
  · rintro ⟨σ₀, rfl, rfl⟩
    simp

/-- Naturality of a comparison `Q (F K) ≅ F' (Q K)`, applied to a map `σ` with `Q x ≫ σ = Q q`. -/
theorem comparison_comp_eq {A B : Type*} [Category* A] [Category* B] (Q : A ⥤ B) (F : A ⥤ A)
    (F' : B ⥤ B) (c : F ⋙ Q ≅ Q ⋙ F') {K X Y X' Y' : A} (x : K ⟶ X) (q : K ⟶ Y)
    (σ : Q.obj X ⟶ Q.obj Y) (h : Q.map x ≫ σ = Q.map q) (u : F.obj X ⟶ X') (v : F.obj Y ⟶ Y')
    (u' : F'.obj (Q.obj X) ≅ Q.obj X') (v' : F'.obj (Q.obj Y) ⟶ Q.obj Y')
    (hu : u'.hom = c.inv.app X ≫ Q.map u) (hv : v' = c.inv.app Y ≫ Q.map v) :
    Q.map (F.map x ≫ u) ≫ u'.inv ≫ F'.map σ ≫ v' = Q.map (F.map q ≫ v) := by
  have hu' : Q.map u ≫ u'.inv = c.hom.app X := by
    rw [Iso.comp_inv_eq, hu, Iso.hom_inv_id_app_assoc]
  have n1 := c.hom.naturality x
  have n2 := c.hom.naturality q
  simp only [Functor.comp_map] at n1 n2
  rw [Q.map_comp, Category.assoc, reassoc_of% hu', reassoc_of% n1, ← F'.map_comp_assoc, h, hv,
    ← reassoc_of% n2, Iso.hom_inv_id_app_assoc, Q.map_comp]

/-- The Koszul condition read in degree `0`: a map is the class with top value `t` exactly if it is the
shift of a map which, on the Koszul complex, is a map of complexes with top value `t`. -/
theorem isKoszulTopEvaluation_iff_unshifted {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (T : ModuleCat.{u} A) (t : T)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T) :
    IsKoszulTopEvaluation A r T t σ ↔
      ∃ (σ₀ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
          (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj T)
        (q : koszulCochain r ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj T),
        koszulTopValue r q = t ∧ IsIso (DerivedCategory.Q.map (koszulCochainAug r)) ∧
          DerivedCategory.Q.map (koszulCochainAug r) ≫ σ₀ = DerivedCategory.Q.map q ∧
          shiftedSingleMap (show 1 + (-1) = (0 : ℤ) by omega)
            (show 1 + (-1 - (c : ℤ)) = -(c : ℤ) by omega) σ₀ = σ := by
  have key := fun q : koszulCochain r ⟶
      (CochainComplex.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj T =>
    map_comp_eq_iff_exists_preimage (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ))
      (DerivedCategory.Q.map (koszulCochainAug r)) (DerivedCategory.Q.map q)
      (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 (-1) 0 (by omega)).app _)
      (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 (-1 - c) (-(c : ℤ))
        (by omega)).app T) σ
  constructor
  · rintro ⟨q, hq, hi, h⟩
    obtain ⟨σ₀, h1, h2⟩ := (key q).mp h
    exact ⟨σ₀, q, hq, hi, h1, h2⟩
  · rintro ⟨σ₀, q, hq, hi, h1, h2⟩
    exact ⟨q, hq, hi, (key q).mpr ⟨σ₀, h1, h2⟩⟩

/-- The formula of `shiftedSingleMap`. -/
theorem shiftedSingleMap_eq {A : Type u} [CommRing A] {M N : ModuleCat.{u} A} {a a' b b' : ℤ}
    (ha : 1 + a' = a) (hb : 1 + b' = b)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N) :
    shiftedSingleMap ha hb σ =
      ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 a' a ha).inv.app M ≫
        (shiftFunctor _ (1 : ℤ)).map σ ≫
          ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 b' b hb).hom.app N :=
  (rfl)

/-- The shift by one of a composite. -/
theorem shiftedSingleMap_comp {A : Type u} [CommRing A] {M N K : ModuleCat.{u} A}
    {a a' b b' d d' : ℤ} (ha : 1 + a' = a) (hb : 1 + b' = b) (hd : 1 + d' = d)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N)
    (τ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) d).obj K) :
    shiftedSingleMap ha hd (σ ≫ τ) = shiftedSingleMap ha hb σ ≫ shiftedSingleMap hb hd τ := by
  simp only [shiftedSingleMap, CategoryTheory.Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_app_assoc]

/-- The shift by one of a map of modules placed in one degree. -/
theorem shiftedSingleMap_single {A : Type u} [CommRing A] {M N : ModuleCat.{u} A}
    {a a' : ℤ} (ha : 1 + a' = a) (f : M ⟶ N) :
    shiftedSingleMap ha ha ((DerivedCategory.singleFunctor (ModuleCat.{u} A) a).map f) =
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) a').map f := by
  have h := ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 a' a ha).hom.naturality f
  simp only [shiftedSingleMap]
  exact (congrArg (fun x => _ ≫ x) h).trans (Iso.inv_hom_id_app_assoc _ _ _)

/-- Precomposition of the shift by one with the shift of a map of complexes. -/
theorem Q_map_shift_comp_shiftedSingleMap {A : Type u} [CommRing A] {M N : ModuleCat.{u} A}
    {a a' b b' : ℤ} (ha : 1 + a' = a) (hb : 1 + b' = b) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (x : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) a).obj M)
    (q : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) b).obj N)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N)
    (h : DerivedCategory.Q.map x ≫ σ = DerivedCategory.Q.map q) :
    DerivedCategory.Q.map (x⟦(1 : ℤ)⟧' ≫
        ((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1 a' a ha).hom.app M) ≫
      shiftedSingleMap ha hb σ =
    DerivedCategory.Q.map (q⟦(1 : ℤ)⟧' ≫
        ((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1 b' b hb).hom.app N) :=
  comparison_comp_eq DerivedCategory.Q (shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) (1 : ℤ))
    (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (1 : ℤ)) (DerivedCategory.Q.commShiftIso (1 : ℤ))
    x q σ h _ _ (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 a' a ha).app M) _
    (Stacks.DeRham.GysinCohomologyBaseChange.derivedCategory_singleFunctors_shiftIso_hom_app 1 a' a ha M)
    (Stacks.DeRham.GysinCohomologyBaseChange.derivedCategory_singleFunctors_shiftIso_hom_app 1 b' b hb N)

end HodgeAtoms
