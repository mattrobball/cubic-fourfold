module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.euler_degree_pullback_finite_modification
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Regular

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

/-- Let `k` be a field, and let `C` and `D` be integral proper curves of dimension one over `k`.
For a finite dominant morphism `g : C ⟶ D` over `k` and an invertible sheaf `M` on `D`, the
Euler-characteristic degree of `g^* M` on `C` equals the function-field extension degree
`[k(C) : g^* k(D)]` times the Euler-characteristic degree of `M` on `D`. -/
@[blueprint "finite_dominant_curve_euler_degree_pullback"]
theorem eulerDegree_pullback_finite_dominant
    (k : Type u) [Field k] {C D : Scheme.{u}}
    [C.Over (Spec (.of k))] [D.Over (Spec (.of k))]
    [C.IsCurveOver k] [D.IsCurveOver k]
    (g : C ⟶ D) [IsFinite g] [IsDominant g] [g.IsOver (Spec (.of k))]
    (M : InvertibleSheaf D) :
    ((InvertibleSheaf.pullback g).obj M).eulerDegree k =
      (Module.finrank (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.fieldRange C.functionField : ℤ) *
        M.eulerDegree k := by
  let ηC := C.fromSpecStalk (genericPoint C)
  let ηD := D.fromSpecStalk (genericPoint D)
  let h : Spec (C.presheaf.stalk (genericPoint C)) ⟶ D := ηC ≫ g
  let Cν : Scheme.{u} := ηC.normalization
  let Dν : Scheme.{u} := ηD.normalization
  let νC : Cν ⟶ C := ηC.fromNormalization
  let νD : Dν ⟶ D := ηD.fromNormalization
  let φ : Spec (C.presheaf.stalk (genericPoint C)) ⟶ Spec (D.presheaf.stalk (genericPoint D)) :=
    Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g)
  have hφ : φ ≫ ηD = h := Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk g
  let q' : h.normalization ⟶ C := h.normalizationDesc ηC g rfl
  let r : Cν ⟶ h.normalization :=
    ηC.normalizationDesc h.toNormalization q' (by simp [q'])
  let p : h.normalization ⟶ Dν := h.normalizationMap ηD φ hφ
  let gν : Cν ⟶ Dν := r ≫ p
  have hcomm : gν ≫ νD = νC ≫ g := by
    calc
      gν ≫ νD = r ≫ (p ≫ νD) := Category.assoc r p νD
      _ = r ≫ h.fromNormalization := by rw [Scheme.Hom.normalizationMap_fromNormalization]
      _ = r ≫ (q' ≫ g) := by rw [Scheme.Hom.normalizationDesc_comp]
      _ = (r ≫ q') ≫ g := (Category.assoc r q' g).symm
      _ = νC ≫ g := by rw [Scheme.Hom.normalizationDesc_comp]
  have : IsFinite νC :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (C ↘ Spec (.of k))
  have : IsFinite νD :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (D ↘ Spec (.of k))
  let _ : Cν.Over (Spec (.of k)) := ⟨νC ≫ C ↘ Spec (.of k)⟩
  let _ : Dν.Over (Spec (.of k)) := ⟨νD ≫ D ↘ Spec (.of k)⟩
  have : νC.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : νD.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Cν.IsCurveOver k := Scheme.IsCurveOver.isCurveOver_normalization k
  have : Dν.IsCurveOver k := Scheme.IsCurveOver.isCurveOver_normalization k
  have hDν_reg : IsRegular Dν := Scheme.IsCurveOver.isRegular_normalization k
  have : gν.IsOver (Spec (.of k)) := ⟨by
    change gν ≫ νD ≫ D ↘ Spec (.of k) = νC ≫ C ↘ Spec (.of k)
    rw [← Category.assoc, hcomm, Category.assoc, HomIsOver.comp_over (f := g) (S := Spec (.of k))]⟩
  have : IsFinite gν := by
    have : IsFinite (gν ≫ νD) := by rw [hcomm]; infer_instance
    exact IsFinite.of_comp gν νD
  have : IsDominant gν := by
    have hcomp_to : ηC.toNormalization ≫ gν = φ ≫ ηD.toNormalization := by
      calc
        ηC.toNormalization ≫ (r ≫ p) = (ηC.toNormalization ≫ r) ≫ p := (Category.assoc _ _ _).symm
        _ = h.toNormalization ≫ p := by rw [Scheme.Hom.toNormalization_normalizationDesc]
        _ = φ ≫ ηD.toNormalization := Scheme.Hom.toNormalization_normalizationMap _ _ _ _
    have hdom_φ : IsDominant φ := by
      have hsurj : Function.Surjective φ := fun _ =>
        ⟨IsLocalRing.closedPoint (C.presheaf.stalk (genericPoint C)), Subsingleton.elim _ _⟩
      exact ⟨hsurj.denseRange⟩
    have hdom_comp : IsDominant (ηC.toNormalization ≫ gν) := by
      rw [hcomp_to]
      infer_instance
    exact IsDominant.of_comp ηC.toNormalization gν
  have : RelativeDimensionLE 1 (Dν ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_topologicalKrullDim_preimage_le _).mpr fun _ ↦
      Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans
        (by simpa using (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Dν) k).le)
  have hval : ∀ y : Dν, ValuationRing (Dν.presheaf.stalk y) := fun y => by
    have : IsRegularLocalRing (Dν.presheaf.stalk y) := hDν_reg.isRegularLocalRing_stalk y
    have hle : ringKrullDim (Dν.presheaf.stalk y) ≤ 1 := by
      rw [ringKrullDim_stalk_eq_coheight]
      exact_mod_cast Scheme.IsCurveOver.coheight_le_one (k := k) y
    exact IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one hle
  have hdeg_νC : ((InvertibleSheaf.pullback νC).obj ((InvertibleSheaf.pullback g).obj M)).eulerDegree k =
      ((InvertibleSheaf.pullback g).obj M).eulerDegree k :=
    eulerDegree_pullback_of_isModification k νC ((InvertibleSheaf.pullback g).obj M)
  have hdeg_νD : ((InvertibleSheaf.pullback νD).obj M).eulerDegree k = M.eulerDegree k :=
    eulerDegree_pullback_of_isModification k νD M
  have hdeg_gν : ((InvertibleSheaf.pullback gν).obj ((InvertibleSheaf.pullback νD).obj M)).eulerDegree k =
      (Module.finrank (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom.fieldRange Cν.functionField : ℤ) *
        ((InvertibleSheaf.pullback νD).obj M).eulerDegree k := by
    have hpull := LineBundleClass.eulerDegree_pullback_of_isDominant k gν
      (LineBundleClass.mk ((InvertibleSheaf.pullback νD).obj M))
    simpa only [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk] using hpull
  have hdeg_eq : ((InvertibleSheaf.pullback νC).obj ((InvertibleSheaf.pullback g).obj M)).eulerDegree k =
      ((InvertibleSheaf.pullback gν).obj ((InvertibleSheaf.pullback νD).obj M)).eulerDegree k := by
    have hm : LineBundleClass.mk ((InvertibleSheaf.pullback νC).obj ((InvertibleSheaf.pullback g).obj M)) =
        LineBundleClass.mk ((InvertibleSheaf.pullback gν).obj ((InvertibleSheaf.pullback νD).obj M)) := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hcomm]
    have h := congrArg (LineBundleClass.eulerDegree k) hm
    simpa only [LineBundleClass.eulerDegree_mk] using h
  have hModIso : ∀ {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B] (m : A ⟶ B) [IsModification m],
      IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap m) := by
    intro A B _ _ m hm
    obtain ⟨U, hUdense, hpreDense, hUiso⟩ := hm.exists_isIso_morphismRestrict
    have hUne : (U : Set B).Nonempty := hUdense.nonempty
    have : Nonempty U := hUne.to_subtype
    have hpreNe : ((m ⁻¹ᵁ U : A.Opens) : Set A).Nonempty := hpreDense.nonempty
    have : Nonempty (m ⁻¹ᵁ U : A.Opens) := hpreNe.to_subtype
    have : IrreducibleSpace U :=
      { toNonempty := hUne.to_subtype
        isPreirreducible_univ := fun s t hs ht ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by
          obtain ⟨x, _, ⟨a', ha', rfl⟩, ⟨b', hb', hEq⟩⟩ :=
            PreirreducibleSpace.isPreirreducible_univ (X := B)
              (Subtype.val '' s) (Subtype.val '' t)
              (U.2.isOpenMap_subtypeVal s hs) (U.2.isOpenMap_subtypeVal t ht)
              ⟨a.1, Set.mem_univ _, a, ha, rfl⟩ ⟨b.1, Set.mem_univ _, b, hb, rfl⟩
          exact ⟨a', Set.mem_univ _, ha', Subtype.ext hEq.symm ▸ hb'⟩ }
    have : IrreducibleSpace (m ⁻¹ᵁ U : A.Opens) :=
      { toNonempty := hpreNe.to_subtype
        isPreirreducible_univ := fun s t hs ht ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by
          obtain ⟨x, _, ⟨a', ha', rfl⟩, ⟨b', hb', hEq⟩⟩ :=
            PreirreducibleSpace.isPreirreducible_univ (X := A)
              (Subtype.val '' s) (Subtype.val '' t)
              ((m ⁻¹ᵁ U).2.isOpenMap_subtypeVal s hs) ((m ⁻¹ᵁ U).2.isOpenMap_subtypeVal t ht)
              ⟨a.1, Set.mem_univ _, a, ha, rfl⟩ ⟨b.1, Set.mem_univ _, b, hb, rfl⟩
          exact ⟨a', Set.mem_univ _, ha', Subtype.ext hEq.symm ▸ hb'⟩ }
    have : IsDominant U.ι := ⟨by
      change Dense (Set.range U.ι)
      simpa [Scheme.Opens.range_ι] using hUdense⟩
    have : IsDominant (m ⁻¹ᵁ U).ι := ⟨by
      change Dense (Set.range (m ⁻¹ᵁ U).ι)
      simpa [Scheme.Opens.range_ι] using hpreDense⟩
    have : IsDominant (m ∣_ U) := by
      have hsurj : Function.Surjective (m ∣_ U) :=
        (Scheme.homeoOfIso (asIso (m ∣_ U))).surjective
      exact ⟨hsurj.denseRange⟩
    have hsq_res : (m ∣_ U) ≫ U.ι = (m ⁻¹ᵁ U).ι ≫ m := by simp
    have hff_res : AlgebraicGeometry.Scheme.Hom.functionFieldMap U.ι ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap (m ∣_ U)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap m) ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap (m ⁻¹ᵁ U).ι) := by
      rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
      simp only [hsq_res]
    have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap (m ∣_ U)) := by
      have : IsDominant (inv (m ∣_ U)) := by
        have hsurj : Function.Surjective (inv (m ∣_ U)) :=
          (Scheme.homeoOfIso (asIso (inv (m ∣_ U)))).surjective
        exact ⟨hsurj.denseRange⟩
      refine ⟨(AlgebraicGeometry.Scheme.Hom.functionFieldMap (inv (m ∣_ U))), ?_, ?_⟩
      · rw [← Scheme.Hom.functionFieldMap_comp]
        simp [Scheme.Hom.functionFieldMap_id]
      · rw [← Scheme.Hom.functionFieldMap_comp]
        simp [Scheme.Hom.functionFieldMap_id]
    have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap m ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap (m ⁻¹ᵁ U).ι)) := by
      rw [← hff_res]
      infer_instance
    exact IsIso.of_isIso_comp_right (AlgebraicGeometry.Scheme.Hom.functionFieldMap m) (AlgebraicGeometry.Scheme.Hom.functionFieldMap (m ⁻¹ᵁ U).ι)
  have hfinrank : Module.finrank (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom.fieldRange Cν.functionField =
      Module.finrank (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.fieldRange C.functionField := by
    have hff : AlgebraicGeometry.Scheme.Hom.functionFieldMap νD ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap νC) := by
      rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
      simp only [hcomm]
    have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap νC) := hModIso νC
    have : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap νD) := hModIso νD
    let eC : C.functionField ≃+* Cν.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap νC)).commRingCatIsoToRingEquiv
    let eD : D.functionField ≃+* Dν.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap νD)).commRingCatIsoToRingEquiv
    have hsq : ∀ x : D.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom (eD x) = eC ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom x) := fun x => by
      exact ConcreteCategory.congr_hom hff x
    let eSub : (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.fieldRange ≃+* (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom.fieldRange :=
      { toFun := fun ⟨y, hy⟩ => ⟨eC y, by
          rcases hy with ⟨x, rfl⟩
          exact ⟨eD x, hsq x⟩⟩
        invFun := fun ⟨y, hy⟩ => ⟨eC.symm y, by
          rcases hy with ⟨x, rfl⟩
          refine ⟨eD.symm x, ?_⟩
          apply eC.injective
          rw [eC.apply_symm_apply, ← hsq, eD.apply_symm_apply]⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext (eC.symm_apply_apply y)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (eC.apply_symm_apply y)
        map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (eC.map_mul a b)
        map_add' := fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (eC.map_add a b) }
    have hcompat : (algebraMap (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom.fieldRange Cν.functionField).comp
        eSub.toRingHom =
        eC.toRingHom.comp (algebraMap (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.fieldRange C.functionField) := by
      ext ⟨y, hy⟩
      rfl
    exact (Algebra.finrank_eq_of_equiv_equiv eSub eC hcompat).symm
  rw [← hdeg_νC, hdeg_eq, hdeg_gν, hdeg_νD, hfinrank]

end HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
