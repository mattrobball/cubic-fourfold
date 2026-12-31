module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitNatural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.restrictShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison_shift
import HodgeAtoms.Nodes.def.SchemeModuleRightDerivedPushforward.rightDerivedPushforwardUnit_commShift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pushforward_base_change_shift.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- The map from the sheaf of `M` on `Spec A` in degree `m' = m - 1` to the derived direct
image along `Spec B → Spec A`, followed by the direct image of the degree `m' = m - 1`
identification of the single complexes and the commutation of the derived direct image
with the shift by one, is the degree `m' = m - 1` identification on the sheaf of `A`-modules
followed by the shift by one of the canonical map in degree `m`. -/
@[reassoc]
theorem affineDirectImageUnit_shift_comm {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {M : ModuleCat.{u} B} {m m' : ℤ} (hm : 1 + m' = m) :
    affineDirectImageUnit φ m' M ≫
        R[Spec.map (CommRingCat.ofHom φ)].map
          (((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
            (1 : ℤ) m' m hm).inv.app ((tilde.functor (CommRingCat.of B)).obj M)) ≫
        (@Functor.commShiftIso _ _ _ _ R[Spec.map (CommRingCat.ofHom φ)] ℤ _ _ _
          (Stacks.Duality.DerivedPushforward.commShift_derivedPushforward _) 1).hom.app
          ((DerivedCategory.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) m).obj
            ((tilde.functor (CommRingCat.of B)).obj M)) =
      ((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
          (1 : ℤ) m' m hm).inv.app ((tilde.functor (CommRingCat.of A)).obj
            ((ModuleCat.restrictScalars φ).obj M)) ≫
        (shiftFunctor _ (1 : ℤ)).map (affineDirectImageUnit φ m M) := by
  rw [← rightDerivedPushforward_commShiftIso_eq_stacks]
  have hτ := Scheme.Modules.rightDerivedPushforwardUnit_commShift (Spec.map (CommRingCat.ofHom φ))
  have hmB : (((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
        (1 : ℤ) m' m hm).inv.app ((tilde.functor (CommRingCat.of B)).obj M)) =
      DerivedCategory.Q.map (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
        (1 : ℤ) m' m hm).inv.app ((tilde.functor (CommRingCat.of B)).obj M)) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app
          ((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) m).obj
            ((tilde.functor (CommRingCat.of B)).obj M)) :=
    SingleFunctors.postcomp_shiftIso_inv_app _ _ _ _ _ _ _
  have hmA : (((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        (1 : ℤ) m' m hm).inv.app ((tilde.functor (CommRingCat.of A)).obj
          ((ModuleCat.restrictScalars φ).obj M))) =
      DerivedCategory.Q.map (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        (1 : ℤ) m' m hm).inv.app ((tilde.functor (CommRingCat.of A)).obj
          ((ModuleCat.restrictScalars φ).obj M))) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app
          ((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of A))) m).obj
            ((tilde.functor (CommRingCat.of A)).obj
              ((ModuleCat.restrictScalars φ).obj M))) :=
    SingleFunctors.postcomp_shiftIso_inv_app _ _ _ _ _ _ _
  rw [affineDirectImageUnit_eq_map φ m' M, hmB]
  have hcomm : (shiftFunctor (DerivedCategory (Spec (CommRingCat.of A)).Modules) (1 : ℤ)).map
      (affineDirectImageUnit φ m M) =
      (shiftFunctor (DerivedCategory (Spec (CommRingCat.of A)).Modules) (1 : ℤ)).map
        ((DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of A)))).map
          (((HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
                (ComplexShape.up ℤ) m).map
              (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom) ≫
            ((HomologicalComplex.singleMapHomologicalComplex
                (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
                (ComplexShape.up ℤ) m).app ((tilde.functor (CommRingCat.of B)).obj M)).inv) ≫
          (Scheme.Modules.rightDerivedPushforwardUnit (Spec.map (CommRingCat.ofHom φ))).app
            ((CochainComplex.singleFunctor (Spec (CommRingCat.of B)).Modules m).obj
              ((tilde.functor (CommRingCat.of B)).obj M))) :=
    congrArg (fun t => (shiftFunctor (DerivedCategory (Spec (CommRingCat.of A)).Modules) (1 : ℤ)).map t)
      (affineDirectImageUnit_eq_map φ m M)
  rw [hcomm, Functor.map_comp (shiftFunctor (DerivedCategory (Spec (CommRingCat.of A)).Modules) (1 : ℤ))]
  have hshift := by
    have h1 := congr_app (hτ.shift_comm (1 : ℤ))
      ((CochainComplex.singleFunctor (Spec (CommRingCat.of B)).Modules m).obj
        ((tilde.functor (CommRingCat.of B)).obj M))
    simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.comp_app] at h1
    exact (Iso.inv_hom_id_app_assoc _ _ _).symm.trans (congrArg _ h1)
  rw [hshift]
  rw [Functor.commShiftIso_comp_inv_app, Functor.commShiftIso_comp_hom_app]
  rw [hmA]
  simp only [Category.assoc]
  have h0 : DerivedCategory.Q.map
        ((Functor.mapHomologicalComplex (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
          (ComplexShape.up ℤ)).map
          (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
            (1 : ℤ) m' m hm).hom.app ((tilde.functor (CommRingCat.of B)).obj M))) ≫
        (Scheme.Modules.rightDerivedPushforwardUnit (Spec.map (CommRingCat.ofHom φ))).app
          ((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) m').obj
            ((tilde.functor (CommRingCat.of B)).obj M)) =
      (Scheme.Modules.rightDerivedPushforwardUnit (Spec.map (CommRingCat.ofHom φ))).app
          (((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) m).obj
            ((tilde.functor (CommRingCat.of B)).obj M))⟦(1 : ℤ)⟧) ≫
        R[Spec.map (CommRingCat.ofHom φ)].map
          (DerivedCategory.Q.map
            (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
              (1 : ℤ) m' m hm).hom.app ((tilde.functor (CommRingCat.of B)).obj M))) := by
    have h := (Scheme.Modules.rightDerivedPushforwardUnit
      (Spec.map (CommRingCat.ofHom φ))).naturality
      (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
        (1 : ℤ) m' m hm).hom.app ((tilde.functor (CommRingCat.of B)).obj M))
    simp only [Functor.comp_map] at h
    exact h
  have hτ : (Scheme.Modules.rightDerivedPushforwardUnit (Spec.map (CommRingCat.ofHom φ))).app
        (((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) m).obj
          ((tilde.functor (CommRingCat.of B)).obj M))⟦(1 : ℤ)⟧) =
      DerivedCategory.Q.map
        ((Functor.mapHomologicalComplex (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
          (ComplexShape.up ℤ)).map
          (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
            (1 : ℤ) m' m hm).hom.app ((tilde.functor (CommRingCat.of B)).obj M))) ≫
        (Scheme.Modules.rightDerivedPushforwardUnit (Spec.map (CommRingCat.ofHom φ))).app
          ((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) m').obj
            ((tilde.functor (CommRingCat.of B)).obj M)) ≫
        R[Spec.map (CommRingCat.ofHom φ)].map
          (DerivedCategory.Q.map
            (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
              (1 : ℤ) m' m hm).inv.app ((tilde.functor (CommRingCat.of B)).obj M))) := by
    rw [← Category.assoc, h0, Category.assoc,
      ← CategoryTheory.Functor.map_comp R[Spec.map (CommRingCat.ofHom φ)],
      ← CategoryTheory.Functor.map_comp DerivedCategory.Q]
    exact ((congrArg (fun t =>
        (Scheme.Modules.rightDerivedPushforwardUnit (Spec.map (CommRingCat.ofHom φ))).app
          (((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) m).obj
            ((tilde.functor (CommRingCat.of B)).obj M))⟦(1 : ℤ)⟧) ≫ t)
      ((congrArg R[Spec.map (CommRingCat.ofHom φ)].map
          ((congrArg DerivedCategory.Q.map
              (Iso.hom_inv_id_app
                ((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
                  (1 : ℤ) m' m hm)
                ((tilde.functor (CommRingCat.of B)).obj M))).trans
            (CategoryTheory.Functor.map_id _ _))).trans
        (CategoryTheory.Functor.map_id _ _))).trans (Category.comp_id _)).symm
  rw [hτ]
  rw [Functor.map_comp R[Spec.map (CommRingCat.ofHom φ)]]
  simp only [Category.assoc]
  conv_rhs => erw [Category.assoc]
  erw [← Functor.commShiftIso_hom_naturality_assoc DerivedCategory.Q,
    Iso.hom_inv_id_app_assoc]
  simp only [← Functor.map_comp_assoc DerivedCategory.Q]
  have hnat : (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        (1 : ℤ) m' m hm).inv.app
          ((tilde.functor (CommRingCat.of A)).obj ((ModuleCat.restrictScalars φ).obj M))) ≫
        ((HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
          (ComplexShape.up ℤ) m).map
          (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom)⟦(1 : ℤ)⟧' =
      ((HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
          (ComplexShape.up ℤ) m').map
          (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom) ≫
        (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
          (1 : ℤ) m' m hm).inv.app
            ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).obj
              ((tilde.functor (CommRingCat.of B)).obj M))) := by
    have h := (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        (1 : ℤ) m' m hm).inv).naturality
      (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M).hom
    simp only [Functor.comp_map] at h
    exact h.symm

  have hH := map_shiftIso_comp_singleMapHomologicalComplex
      (F := Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
      1 m' m hm ((tilde.functor (CommRingCat.of B)).obj M)
  have hG2 : (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        (1 : ℤ) m' m hm).inv.app
          ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).obj
            ((tilde.functor (CommRingCat.of B)).obj M))) ≫
        (((HomologicalComplex.singleMapHomologicalComplex
          (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))) (ComplexShape.up ℤ) m).app
            ((tilde.functor (CommRingCat.of B)).obj M)).inv)⟦(1 : ℤ)⟧' ≫
        ((Functor.mapHomologicalComplex (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
          (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).inv.app
          ((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) m).obj
            ((tilde.functor (CommRingCat.of B)).obj M)) ≫
        (Functor.mapHomologicalComplex (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
          (ComplexShape.up ℤ)).map
          (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of B)))).shiftIso
            (1 : ℤ) m' m hm).hom.app ((tilde.functor (CommRingCat.of B)).obj M)) =
      ((HomologicalComplex.singleMapHomologicalComplex
        (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))) (ComplexShape.up ℤ) m').app
          ((tilde.functor (CommRingCat.of B)).obj M)).inv := by
    have cancel {C : Type (u+1)} [Category.{u} C] {a b c d e : C}
        (f : a ⟶ b) (t : b ≅ e) (i : a ≅ c) (j : c ≅ d) (k : d ≅ e)
        (h : f ≫ t.hom = i.hom ≫ j.hom ≫ k.hom) :
        k.inv ≫ j.inv ≫ i.inv ≫ f = t.inv := by
      apply (cancel_mono t.hom).mp
      simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    exact cancel _
      ((HomologicalComplex.singleMapHomologicalComplex
        (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))) (ComplexShape.up ℤ) m').app
          ((tilde.functor (CommRingCat.of B)).obj M))
      (((Functor.mapHomologicalComplex (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
          (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).app
          ((CochainComplex.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) m).obj
            ((tilde.functor (CommRingCat.of B)).obj M)))
      ((shiftFunctor _ (1 : ℤ)).mapIso ((HomologicalComplex.singleMapHomologicalComplex
          (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))) (ComplexShape.up ℤ) m).app
            ((tilde.functor (CommRingCat.of B)).obj M)))
      (((CochainComplex.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        (1 : ℤ) m' m hm).app
          ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).obj
            ((tilde.functor (CommRingCat.of B)).obj M))) hH
  conv_lhs => erw [Category.assoc]
  refine congrArg₂ CategoryStruct.comp (congrArg DerivedCategory.Q.map ?_) ?_
  case refine_2 => rfl
  have paste {C : Type (u+1)} [Category.{u} C] {a b c d e f g : C}
      (i : a ⟶ b) (j : b ⟶ c) (k : a ⟶ d) (l : d ⟶ c)
      (m : c ⟶ e) (n : e ⟶ f) (o : f ⟶ g) (t : d ⟶ g)
      (h : i ≫ j = k ≫ l) (h' : l ≫ m ≫ n ≫ o = t) :
      k ≫ t = i ≫ (j ≫ m) ≫ n ≫ o := by
    rw [← h', Category.assoc, ← Category.assoc i j, h, Category.assoc]
  refine Eq.trans (paste _ _ _ _ _ _ _ _ hnat hG2) ?_
  refine congrArg₂ CategoryStruct.comp rfl (congrArg₂ CategoryStruct.comp ?_ rfl)
  exact ((shiftFunctor _ (1 : ℤ)).map_comp _ _).symm

/-- The shift by one of the sheaf map given by a map of modules placed in one degree is the
sheaf map given by the shift by one of that map. -/
theorem tildeDerivedMap_shift_comm {A : Type u} [CommRing A]
    {M N : ModuleCat.{u} A} {m m' n n' : ℤ} (hm : 1 + m' = m) (hn : 1 + n' = n)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) m).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj N) :
    ((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        (1 : ℤ) m' m hm).inv.app ((tilde.functor (CommRingCat.of A)).obj M) ≫
      (shiftFunctor _ (1 : ℤ)).map (tildeDerivedMap σ) ≫
        ((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
          (1 : ℤ) n' n hn).hom.app ((tilde.functor (CommRingCat.of A)).obj N) =
      tildeDerivedMap (shiftedSingleMap hm hn σ) := by
  let : (tilde.functor (CommRingCat.of A)).Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  let : Limits.PreservesFiniteLimits (tilde.functor (CommRingCat.of A)) :=
    preservesFiniteLimits_tildeFunctor
  let : (tilde.functor (CommRingCat.of A)).IsLeftAdjoint :=
    (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  let : Limits.PreservesFiniteColimits (tilde.functor (CommRingCat.of A)) := inferInstance
  let F := tilde.functor (CommRingCat.of A)
  let p := fun {a a' : ℤ} (ha : 1 + a' = a) (M : ModuleCat.{u} A) =>
    ((F.mapDerivedCategory.commShiftIso (1 : ℤ)).app
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M)).symm ≪≫
      F.mapDerivedCategory.mapIso
        (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 a' a ha).app M)
  have hp : ∀ {a a' : ℤ} (ha : 1 + a' = a) (M : ModuleCat.{u} A),
      (p ha M).hom ≫ ((F.mapDerivedCategorySingleFunctor a').app M).hom =
        ((shiftFunctor _ (1 : ℤ)).mapIso
            ((F.mapDerivedCategorySingleFunctor a).app M)).hom ≫
          (((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
              1 a' a ha).app (F.obj M)).hom :=
    fun ha M =>
      (Category.assoc _ _ _).trans (mapDerivedCategorySingleFunctor_shift F ha M)
  have h := iso_square_transport (p hm M) ((F.mapDerivedCategorySingleFunctor m').app M)
    ((shiftFunctor _ (1 : ℤ)).mapIso ((F.mapDerivedCategorySingleFunctor m).app M))
    (((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        1 m' m hm).app (F.obj M)) (hp hm M) (p hn N)
    ((F.mapDerivedCategorySingleFunctor n').app N)
    ((shiftFunctor _ (1 : ℤ)).mapIso ((F.mapDerivedCategorySingleFunctor n).app N))
    (((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        1 n' n hn).app (F.obj N)) (hp hn N)
    ((shiftFunctor _ (1 : ℤ)).map (F.mapDerivedCategory.map σ))
  have hcore : (p hm M).inv ≫ (shiftFunctor _ (1 : ℤ)).map
        (F.mapDerivedCategory.map σ) ≫ (p hn N).hom =
      F.mapDerivedCategory.map
          (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 m' m hm).inv.app M) ≫
        F.mapDerivedCategory.map ((shiftFunctor _ (1 : ℤ)).map σ) ≫
          F.mapDerivedCategory.map
            (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso 1 n' n hn).hom.app N) := by
    have n := (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.naturality σ
    simp only [Functor.comp_map] at n
    simp only [p, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom, Category.assoc]
    rw [← reassoc_of% n, Iso.hom_inv_id_app_assoc]
  rw [tildeDerivedMap_eq σ, tildeDerivedMap_eq (shiftedSingleMap hm hn σ),
    shiftedSingleMap_eq hm hn σ]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  have h2 := h
  simp only [Category.assoc, CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom,
    Iso.app_inv, Iso.app_hom] at h2
  rw [← h2]
  trans ((F.mapDerivedCategorySingleFunctor m').inv.app M) ≫
      ((p hm M).inv ≫ (shiftFunctor _ (1 : ℤ)).map (F.mapDerivedCategory.map σ) ≫ (p hn N).hom) ≫
    (F.mapDerivedCategorySingleFunctor n').hom.app N
  · simp only [Category.assoc]
  · rw [hcore]
    simp only [Category.assoc]
    rfl

end HodgeAtoms
