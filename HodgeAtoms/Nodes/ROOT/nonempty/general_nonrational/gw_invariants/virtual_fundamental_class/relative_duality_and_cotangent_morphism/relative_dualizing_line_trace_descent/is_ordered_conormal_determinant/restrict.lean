module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.pullback.first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.pullback.sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.pullback.exterior_power_mk
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Tactic.CategoryTheory.Slice

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp
  derivedStructureSheaf pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- The ordered frame of the conormal determinant restricts to smaller affine opens. -/
theorem IsOrderedConormalDeterminant.restrict
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i] {c : ℕ}
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] (r : Fin c → A)
    (hI : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) ≤ (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (sq' : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))))))) i (Spec.map (CommRingCat.ofHom φ) ≫ a))
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (h : IsOrderedConormalDeterminant i r a k sq eI eE) :
    ∃ eI' : (pullback (Spec.map (CommRingCat.ofHom φ) ≫ a)).obj i.ker.sheaf ≅ tilde (ModuleCat.of A' (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))))),
      IsOrderedConormalDeterminant i (φ ∘ r) (Spec.map (CommRingCat.ofHom φ) ≫ a) (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k) sq' eI'
        (pullbackFrameRestrict _ k eE) := by
  let I : Ideal A := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let I' : Ideal A' := Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))
  let j : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom φ)
  let q : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let q' : Spec (CommRingCat.of (A' ⧸ I')) ⟶ Spec (CommRingCat.of A') :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I'))
  let g : Spec (CommRingCat.of (A' ⧸ I')) ⟶ Spec (CommRingCat.of (A ⧸ I)) :=
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap I' φ hI))
  have hs : I' = I.map φ := by
    dsimp only [I, I']
    rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange]
    simp only [Ideal.map_ofList, List.map_ofFn]
  have hflat : φ.Flat := by
    have h := Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map (CommRingCat.ofHom φ)))
    simpa using h
  let β : (ModuleCat.extendScalars φ).obj (ModuleCat.of A I) ≅ ModuleCat.of A' I' :=
    Stacks.StacksDraft.PseudoCoherence.extendScalarsIdealIso φ hflat I ≪≫
      eqToIso (congrArg (fun J : Ideal A' => ModuleCat.of A' J) hs.symm)
  have hsub : (eqToIso (congrArg (fun J : Ideal A' => ModuleCat.of A' J) hs.symm)).hom ≫
      ModuleCat.ofHom (Submodule.subtype I') =
      ModuleCat.ofHom (Submodule.subtype (I.map φ)) := by
    have hgen : ∀ {J K : Ideal A'} (h : J = K),
        (eqToIso (congrArg (fun J : Ideal A' => ModuleCat.of A' J) h)).hom ≫
          ModuleCat.ofHom (Submodule.subtype K) =
        ModuleCat.ofHom (Submodule.subtype J) := by
      intro J K h
      cases h
      simp
    exact hgen hs.symm
  have hβ : β.hom ≫ ModuleCat.ofHom (Submodule.subtype I') =
      (ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)) ≫
        extendScalarsUnitMap φ := by
    dsimp only [β]
    rw [Iso.trans_hom, Category.assoc, hsub]
    exact extendScalarsIdealIso_hom_comp_subtype φ hflat I
  let eI' : (pullback (j ≫ a)).obj i.ker.sheaf ≅ tilde (ModuleCat.of A' I') :=
    ((pullbackComp j a).app i.ker.sheaf).symm ≪≫
      (pullback j).mapIso eI ≪≫
      (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).app (ModuleCat.of A I) ≪≫
      (tilde.functor (CommRingCat.of A')).mapIso β
  refine ⟨eI', ?_⟩
  rw [isOrderedConormalDeterminant_iff]
  refine ⟨?_, ?_⟩
  · have hord_first := orderedConormal_first_pullback i φ I I' β hβ a eI
      ((isOrderedConormalDeterminant_iff i r a k sq eI eE).mp h).1
    simpa only [eI', j] using hord_first
  · let Y : Scheme.{u} := Spec (CommRingCat.of (A ⧸ I))
    let Y' : Scheme.{u} := Spec (CommRingCat.of (A' ⧸ I'))
    let E : C.Modules := i.conormal.obj
    let L : C.Modules := (SheafOfModules.exteriorPower C.sheaf c).obj E
    let N : Y.Modules := (pullback k).obj E
    let N' : Y'.Modules := (pullback (g ≫ k)).obj E
    let extN : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf c).obj N
    let extN' : Y'.Modules := (SheafOfModules.exteriorPower Y'.sheaf c).obj N'
    let eE' : (pullback (g ≫ k)).obj L ≅ 𝟙_ Y'.Modules := pullbackFrameRestrict g k eE
    let rI : Fin c → I := fun t => ⟨r t, by
      change r t ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
      rw [koszulSequenceIdeal_eq_functionalRange]
      exact Ideal.subset_span (by simp [List.mem_ofFn])⟩
    let rI' : Fin c → I' := fun t => ⟨(φ ∘ r) t, by
      change (φ ∘ r) t ∈ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))
      rw [koszulSequenceIdeal_eq_functionalRange]
      exact Ideal.subset_span (by simp [List.mem_ofFn])⟩
    let mk : Fin c → (SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf ⟶
        (pullback a).obj i.ker.sheaf) := fun t =>
      (tildeSelf (R := CommRingCat.of A)).inv ≫
        (tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI t))) ≫ eI.inv
    let mk' : Fin c → (SheafOfModules.unit (Spec (CommRingCat.of A')).ringCatSheaf ⟶
        (pullback (j ≫ a)).obj i.ker.sheaf) := fun t =>
      (tildeSelf (R := CommRingCat.of A')).inv ≫
        (tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' (rI' t))) ≫ eI'.inv
    let v : (pullback q).obj ((pullback a).obj i.ker.sheaf) ≅ (pullback k).obj E :=
      (pullbackComp q a).app i.ker.sheaf ≪≫
        (pullbackCongr sq.w.symm).app i.ker.sheaf ≪≫
        ((pullbackComp k i).app i.ker.sheaf).symm ≪≫
        (pullback k).mapIso i.conormalObjIsoPullbackKer.symm
    let v' : (pullback q').obj ((pullback (j ≫ a)).obj i.ker.sheaf) ≅ (pullback (g ≫ k)).obj E :=
      (pullbackComp q' (j ≫ a)).app i.ker.sheaf ≪≫
        (pullbackCongr sq'.w.symm).app i.ker.sheaf ≪≫
        ((pullbackComp (g ≫ k) i).app i.ker.sheaf).symm ≪≫
        (pullback (g ≫ k)).mapIso i.conormalObjIsoPullbackKer.symm
    let m : Fin c → (𝟙_ Y.Modules ⟶ N) := fun t =>
      (pullbackObjUnitIso q).inv ≫ (pullback q).map (mk t) ≫ v.hom
    let m' : Fin c → (𝟙_ Y'.Modules ⟶ N') := fun t =>
      (pullbackObjUnitIso q').inv ≫ (pullback q').map (mk' t) ≫ v'.hom
    let s : Fin c → N.val.obj (Opposite.op ⊤) := fun t =>
      (m t).val.app (Opposite.op ⊤) (1 : Γ(Y, ⊤))
    let s' : Fin c → N'.val.obj (Opposite.op ⊤) := fun t =>
      (m' t).val.app (Opposite.op ⊤) (1 : Γ(Y', ⊤))
    have h2orig : ((eE.inv ≫ (pullbackExteriorPowerComparison k c).app E).val.app
          (Opposite.op ⊤) (1 : Γ(Y, ⊤))) =
        N.exteriorPowerMk (R := Y.sheaf) (Opposite.op ⊤) s := by
      rw [SheafOfModules.exteriorPowerMk_def (R := Y.sheaf) (M := N) (n := c)
        (U := Opposite.op ⊤) (m := s)]
      exact ((isOrderedConormalDeterminant_iff i r a k sq eI eE).mp h).2
    have hcomm : g ≫ q = q' ≫ j := by
      dsimp only [g, q, q', j]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
    have hmk_t (t : Fin c) : mk' t =
        (pullbackObjUnitIso j).inv ≫ (pullback j).map (mk t) ≫
          (pullbackComp j a).hom.app i.ker.sheaf := by
      have h := mk_pullback_restrict i φ I I' β hβ a eI (rI t) (rI' t) rfl
      simpa only [j, eI', mk, mk', rI, rI'] using h
    have hm_eq (t : Fin c) : m' t =
        (pullbackObjUnitIso g).inv ≫ (pullback g).map (m t) ≫
          (pullbackComp g k).hom.app i.conormal.obj := by
      have h := conormalSection_pullback (i := i) (j := j) (a := a) (q := q) (q' := q')
        (g := g) (k := k) hcomm sq sq' (mk t) (mk' t) (hmk_t t)
      dsimp only [m, m', v, v', E, N', N, Y', Y, g, q, q', j, I, I'] at h ⊢
      exact h
    let α : (pullback g).obj N ≅ N' := (pullbackComp g k).app E
    have hs_unit (t : Fin c) : s t = N.unitHomEquivTop (m t) := by
      dsimp only [s]
      exact (Scheme.Modules.unitHomEquivTop_apply (X := Y) N (m t)).symm
    have hs'_unit (t : Fin c) : s' t = N'.unitHomEquivTop (m' t) := by
      dsimp only [s']
      exact (Scheme.Modules.unitHomEquivTop_apply (X := Y') N' (m' t)).symm
    have hmid (t : Fin c) : ((pullback g).map (m t)).app ⊤
        (((pullback g).obj (𝟙_ Y.Modules)).unitHomEquivTop (pullbackObjUnitIso g).inv) =
        g.pullbackSections N ⊤ (s t) := by
      have hunit : (((pullback g).obj (𝟙_ Y.Modules)).unitHomEquivTop
          (pullbackObjUnitIso g).inv) =
          g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤)) := by
        have h1 := Scheme.Modules.unitHomEquivTop_apply (X := Y')
          ((pullback g).obj (𝟙_ Y.Modules)) (pullbackObjUnitIso g).inv
        rw [h1]
        exact Scheme.Hom.pullbackObjUnitIso_inv_app_one (g := g)
      have hnat := Scheme.Hom.pullbackSections_naturality (g := g) (M := 𝟙_ Y.Modules) (U := ⊤)
        (f := m t) (s := (1 : Γ(Y, ⊤)))
      rw [hunit]
      simp only [Scheme.Hom.preimage_top, s, Scheme.Modules.Hom.app_apply] at hnat ⊢
      exact hnat
    have hsec (t : Fin c) : s' t =
        α.hom.app ⊤ (g.preimage_top ▸ g.pullbackSections N ⊤ (s t)) := by
      refine (hs'_unit t).trans ?_
      have h1 : N'.unitHomEquivTop (m' t) =
          N'.unitHomEquivTop ((pullbackObjUnitIso g).inv ≫
            (pullback g).map (m t) ≫ α.hom) := by
        rw [hm_eq t]
        congr 1
      refine h1.trans ?_
      have h2 : N'.unitHomEquivTop ((pullbackObjUnitIso g).inv ≫
            (pullback g).map (m t) ≫ α.hom) =
          α.hom.app ⊤ (((pullback g).obj N).unitHomEquivTop
            ((pullbackObjUnitIso g).inv ≫ (pullback g).map (m t))) :=
        Scheme.Modules.unitHomEquivTop_comp (X := Y') ((pullback g).obj N)
          ((pullbackObjUnitIso g).inv ≫ (pullback g).map (m t)) α.hom
      refine h2.trans ?_
      have h3 : α.hom.app ⊤ (((pullback g).obj N).unitHomEquivTop
            ((pullbackObjUnitIso g).inv ≫ (pullback g).map (m t))) =
          α.hom.app ⊤ (((pullback g).map (m t)).app ⊤
            (((pullback g).obj (𝟙_ Y.Modules)).unitHomEquivTop
              (pullbackObjUnitIso g).inv)) :=
        congrArg (fun x => α.hom.app ⊤ x)
          (Scheme.Modules.unitHomEquivTop_comp (X := Y')
            ((pullback g).obj (𝟙_ Y.Modules)) (pullbackObjUnitIso g).inv
            ((pullback g).map (m t)))
      refine h3.trans ?_
      have h4 : α.hom.app ⊤ (((pullback g).map (m t)).app ⊤
            (((pullback g).obj (𝟙_ Y.Modules)).unitHomEquivTop
              (pullbackObjUnitIso g).inv)) =
          α.hom.app ⊤ (g.pullbackSections N ⊤ (s t)) := by rw [hmid t]
      exact h4
    have hs_fun : s' = fun t =>
        α.hom.app ⊤ (g.preimage_top ▸ g.pullbackSections N ⊤ (s t)) := funext hsec
    have hwedge :
        N'.exteriorPowerMk (R := Y'.sheaf) (Opposite.op ⊤) s' =
          ((SheafOfModules.exteriorPower Y'.sheaf c).map α.hom).val.app (Opposite.op ⊤)
            (((pullbackExteriorPowerComparison g c).app N).val.app (Opposite.op ⊤)
              (g.preimage_top ▸ g.pullbackSections
                ((SheafOfModules.exteriorPower Y.sheaf c).obj N) ⊤
                (N.exteriorPowerMk (R := Y.sheaf) (Opposite.op ⊤) s))) := by
      rw [hs_fun]
      exact exteriorPowerMk_pullback (C := C) (Y := Y) (Y' := Y') g k c E s
    have hunit_val : ((pullbackObjUnitIso g).inv).val.app (Opposite.op ⊤)
          (1 : Γ(Y', ⊤)) =
        g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤)) := by
      rw [← Scheme.Modules.Hom.app_apply ((pullbackObjUnitIso g).inv) ⊤ (1 : Γ(Y', ⊤))]
      exact Scheme.Hom.pullbackObjUnitIso_inv_app_one (g := g)
    have happ {M N P : Y'.Modules} (φ : M ⟶ N) (ψ : N ⟶ P) (U : Y'.Opens)
        (x : Γ(M, U)) :
        (ConcreteCategory.hom ((φ ≫ ψ).val.app (Opposite.op U))) x =
          (ConcreteCategory.hom (ψ.val.app (Opposite.op U)))
            ((ConcreteCategory.hom (φ.val.app (Opposite.op U))) x) := by
      rfl
    have hEinv : eE'.inv = (pullbackObjUnitIso g).inv ≫
        (pullback g).map eE.inv ≫ (pullbackComp g k).hom.app L :=
      pullbackFrameRestrict_inv g k eE
    have h1 : (pullbackExteriorPowerComparison (g ≫ k) c).app E =
        (pullbackComp g k).inv.app L ≫
          (pullback g).map ((pullbackExteriorPowerComparison k c).app E) ≫
            (pullbackExteriorPowerComparison g c).app N ≫
              (SheafOfModules.exteriorPower Y'.sheaf c).map
                ((pullbackComp g k).hom.app E) := by
      let ext := SheafOfModules.exteriorPower Y'.sheaf c
      let cmp := (pullbackExteriorPowerComparison (g ≫ k) c).app E
      let C := (pullbackComp g k).inv.app L
      let P := (pullback g).map ((pullbackExteriorPowerComparison k c).app E)
      let Q := (pullbackExteriorPowerComparison g c).app N
      let R := ext.map ((pullbackComp g k).hom.app E)
      have hcomp := TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp g k c E
      have hid : (pullbackComp g k).inv.app E ≫ (pullbackComp g k).hom.app E =
          𝟙 ((pullback (g ≫ k)).obj E) :=
        Iso.inv_hom_id_app (pullbackComp g k) E
      have hmap : ext.map ((pullbackComp g k).inv.app E) ≫
          ext.map ((pullbackComp g k).hom.app E) = 𝟙 _ :=
        (Functor.map_comp ext ((pullbackComp g k).inv.app E)
          ((pullbackComp g k).hom.app E)).symm.trans
          ((congrArg (fun z => ext.map z) hid).trans (ext.map_id _))
      have hstep : (cmp ≫ ext.map ((pullbackComp g k).inv.app E)) ≫ R = cmp :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun z => cmp ≫ z) hmap).trans (Category.comp_id cmp))
      have hcomp' : cmp ≫ ext.map ((pullbackComp g k).inv.app E) = C ≫ P ≫ Q := hcomp
      have hfinal : (C ≫ P ≫ Q) ≫ R = C ≫ P ≫ Q ≫ R :=
        (Category.assoc C (P ≫ Q) R).trans
          (congrArg (fun z => C ≫ z) (Category.assoc P Q R))
      exact hstep.symm.trans ((congrArg (fun z => z ≫ R) hcomp').trans hfinal)
    have hcoh : (pullbackComp g k).hom.app L ≫
        (pullbackExteriorPowerComparison (g ≫ k) c).app E =
        (pullback g).map ((pullbackExteriorPowerComparison k c).app E) ≫
          (pullbackExteriorPowerComparison g c).app N ≫
            (SheafOfModules.exteriorPower Y'.sheaf c).map
              ((pullbackComp g k).hom.app E) := by
      rw [h1, ← Category.assoc, Iso.hom_inv_id_app (pullbackComp g k) L,
        Category.id_comp]
    have hmorph : eE'.inv ≫ (pullbackExteriorPowerComparison (g ≫ k) c).app E =
        (pullbackObjUnitIso g).inv ≫
          (pullback g).map (eE.inv ≫ (pullbackExteriorPowerComparison k c).app E) ≫
            (pullbackExteriorPowerComparison g c).app N ≫
              (SheafOfModules.exteriorPower Y'.sheaf c).map
                ((pullbackComp g k).hom.app E) := by
      rw [hEinv]
      slice_lhs 3 4 => rw [hcoh]
      slice_lhs 2 3 => rw [← Functor.map_comp (pullback g) eE.inv
        ((pullbackExteriorPowerComparison k c).app E)]
    have hαhom : (pullbackComp g k).hom.app E = α.hom := by
      dsimp only [α]
      exact (Iso.app_hom (pullbackComp g k) E).symm
    have hnat0 : ((pullback g).map
          (eE.inv ≫ (pullbackExteriorPowerComparison k c).app E)).val.app
            (Opposite.op ⊤)
          (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤))) =
        g.pullbackSections extN ⊤
          (N.exteriorPowerMk (R := Y.sheaf) (Opposite.op ⊤) s) := by
      let g0 := eE.inv ≫ (pullbackExteriorPowerComparison k c).app E
      have h := Scheme.Hom.pullbackSections_naturality (g := g) (M := 𝟙_ Y.Modules)
        (U := ⊤) (f := g0) (s := (1 : Γ(Y, ⊤)))
      rw [Scheme.Modules.Hom.app_apply ((pullback g).map g0) (g ⁻¹ᵁ ⊤)
        (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤)))] at h
      rw [Scheme.Modules.Hom.app_apply g0 ⊤ (1 : Γ(Y, ⊤))] at h
      rw [h2orig] at h
      dsimp only [Y, N, extN, g0] at h ⊢
      exact h
    have hcalc : ((eE'.inv ≫
          (pullbackExteriorPowerComparison (g ≫ k) c).app E).val.app
            (Opposite.op ⊤) (1 : Γ(Y', ⊤))) =
        N'.exteriorPowerMk (R := Y'.sheaf) (Opposite.op ⊤) s' := by
      rw [hmorph]
      have hstep1 : (ConcreteCategory.hom
            (((((pullbackObjUnitIso g).inv) ≫
                (pullback g).map (eE.inv ≫ (pullbackExteriorPowerComparison k c).app E) ≫
                  (pullbackExteriorPowerComparison g c).app N ≫
                    (SheafOfModules.exteriorPower Y'.sheaf c).map
                      ((pullbackComp g k).hom.app E)).val.app (Opposite.op ⊤)))) (1 : Γ(Y', ⊤)) =
          (ConcreteCategory.hom
            ((((pullback g).map (eE.inv ≫ (pullbackExteriorPowerComparison k c).app E) ≫
                  (pullbackExteriorPowerComparison g c).app N ≫
                    (SheafOfModules.exteriorPower Y'.sheaf c).map
                      ((pullbackComp g k).hom.app E)).val.app (Opposite.op ⊤))))
            ((ConcreteCategory.hom
              (((pullbackObjUnitIso g).inv).val.app (Opposite.op ⊤))) (1 : Γ(Y', ⊤))) :=
        happ ((pullbackObjUnitIso g).inv) _ ⊤ (1 : Γ(Y', ⊤))
      rw [hstep1, hunit_val]
      have hstep2 : (ConcreteCategory.hom
            (((((pullback g).map
                (eE.inv ≫ (pullbackExteriorPowerComparison k c).app E)) ≫
                  (pullbackExteriorPowerComparison g c).app N ≫
                    (SheafOfModules.exteriorPower Y'.sheaf c).map
                      ((pullbackComp g k).hom.app E)).val.app (Opposite.op ⊤))))
            (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤))) =
          (ConcreteCategory.hom
            ((((((pullbackExteriorPowerComparison g c).app N) ≫
                    (SheafOfModules.exteriorPower Y'.sheaf c).map
                      ((pullbackComp g k).hom.app E))).val.app (Opposite.op ⊤))))
            ((ConcreteCategory.hom
              (((((pullback g).map
                (eE.inv ≫ (pullbackExteriorPowerComparison k c).app E))).val.app
                  (Opposite.op ⊤))))
              (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤)))) :=
        happ ((pullback g).map (eE.inv ≫
          (pullbackExteriorPowerComparison k c).app E)) _ ⊤
          (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤)))
      rw [hstep2, hnat0]
      have hstep3 : (ConcreteCategory.hom
            ((((((pullbackExteriorPowerComparison g c).app N) ≫
                    (SheafOfModules.exteriorPower Y'.sheaf c).map
                      ((pullbackComp g k).hom.app E))).val.app (Opposite.op ⊤))))
            (g.pullbackSections extN ⊤
              (N.exteriorPowerMk (R := Y.sheaf) (Opposite.op ⊤) s)) =
          (ConcreteCategory.hom
            (((((SheafOfModules.exteriorPower Y'.sheaf c).map
                  ((pullbackComp g k).hom.app E)).val.app (Opposite.op ⊤)))))
            ((ConcreteCategory.hom
              (((((pullbackExteriorPowerComparison g c).app N)).val.app
                (Opposite.op ⊤))))
              (g.pullbackSections extN ⊤
                (N.exteriorPowerMk (R := Y.sheaf) (Opposite.op ⊤) s))) :=
        happ ((pullbackExteriorPowerComparison g c).app N)
          ((SheafOfModules.exteriorPower Y'.sheaf c).map
            ((pullbackComp g k).hom.app E)) ⊤
          (g.pullbackSections extN ⊤
            (N.exteriorPowerMk (R := Y.sheaf) (Opposite.op ⊤) s))
      rw [hstep3]
      have hmapα : (SheafOfModules.exteriorPower Y'.sheaf c).map
            ((pullbackComp g k).hom.app E) =
          (SheafOfModules.exteriorPower Y'.sheaf c).map α.hom :=
        congrArg (fun z => (SheafOfModules.exteriorPower Y'.sheaf c).map z) hαhom
      rw [hmapα, hwedge]
    have hwdef := SheafOfModules.exteriorPowerMk_def (R := Y'.sheaf) (M := N')
      (n := c) (U := Opposite.op ⊤) (m := s')
    exact hcalc.trans hwdef

end HodgeAtoms
