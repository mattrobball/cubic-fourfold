module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup.finite_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup.finite_subfamily
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.CategoryTheory.Subobject.Lattice
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory MonObj TensorProduct

universe u

namespace HodgeAtoms.Offline

/-- The real scheme point of the native `GL_n/ℚ` induced by the existing Hodge circle action.
The basis is the scalar extension of the given rational basis of `H`; the ambient group scheme
is the native `TauCeti.GeneralLinear.groupScheme ℚ n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.circle_real_scheme_point"]
def circleActionRealSchemePoint (H : Type u) [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (n : ℕ) (b : Module.Basis (Fin n) ℚ H)
    (D : RationalHodgeStructure H)
    (z : Circle) :
    (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (TauCeti.GeneralLinear.groupScheme ℚ n).X :=
  (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ)
    (n := n) (A := ℝ)).symm
      ((Algebra.TensorProduct.basis ℝ b).toGL
        (HodgeAtoms.CircleAction.circle_action D z))

/-- A rational closed subgroup contains the actual Hodge circle image when each real scheme
point in that image factors through the subgroup inclusion. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.circle_image_contained"]
def circleImageContained (H : Type u) [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (n : ℕ) (b : Module.Basis (Fin n) ℚ H)
    (D : RationalHodgeStructure H)
    (P : TauCeti.ClosedSubgroupScheme
      (TauCeti.GeneralLinear.groupScheme ℚ n)) : Prop :=
  ∀ c ∈ Set.range (circleActionRealSchemePoint H n b D),
    ∃ p : (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj P.1),
      p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
        (Subobject.arrow P.1) = c

end HodgeAtoms.Offline

namespace HodgeAtoms

/-- The actual Hodge circle image in the native rational general linear group is contained in a
unique smallest rational closed subgroup scheme. Containment means factorization of every real
scheme point induced by the existing circle action through the subgroup inclusion. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup"]
theorem exists_unique_smallest_rational_subgroup
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) :
    ∃! P : TauCeti.ClosedSubgroupScheme
        (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)),
      HodgeAtoms.Offline.circleImageContained H (Module.finrank ℚ H)
        (Module.finBasis ℚ H) D P ∧
      ∀ Q : TauCeti.ClosedSubgroupScheme
          (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)),
        HodgeAtoms.Offline.circleImageContained H (Module.finrank ℚ H)
          (Module.finBasis ℚ H) D Q → P.1 ≤ Q.1 := by
  classical
  let n := Module.finrank ℚ H
  let b := Module.finBasis ℚ H
  let G := TauCeti.GeneralLinear.groupScheme ℚ n
  let Fgt := Grp.forget (Over (Spec (CommRingCat.of ℚ)))
  have hTopImm : TauCeti.closedSubgroupMorphismProperty (Spec (CommRingCat.of ℚ))
      (⊤ : Subobject G).arrow := by
    rw [TauCeti.closedSubgroupMorphismProperty_iff]
    have hIso : IsIso ((⊤ : Subobject G).arrow) := Subobject.top_arrow_isIso
    have hIsoHom : IsIso ((⊤ : Subobject G).arrow.hom.hom) := by
      have : IsIso ((⊤ : Subobject G).arrow) := hIso
      infer_instance
    have hIsoLeft : IsIso ((⊤ : Subobject G).arrow.hom.hom.left) := by
      have : IsIso ((⊤ : Subobject G).arrow.hom.hom) := hIsoHom
      infer_instance
    exact inferInstance
  let top : TauCeti.ClosedSubgroupScheme G := ⟨⊤, hTopImm⟩
  have hTop : HodgeAtoms.Offline.circleImageContained H n b D top := by
    intro c _
    dsimp only [top]
    refine ⟨c ≫ Fgt.map (inv (⊤ : Subobject G).arrow), ?_⟩
    exact
      (Category.assoc c (Fgt.map (inv (⊤ : Subobject G).arrow))
          (Fgt.map ((⊤ : Subobject G).arrow))).trans <|
      (congrArg (fun k => c ≫ k) <|
        ((Fgt.map_comp (inv (⊤ : Subobject G).arrow) ((⊤ : Subobject G).arrow)).symm.trans <|
          (congrArg Fgt.map (IsIso.inv_hom_id ((⊤ : Subobject G).arrow))).trans <|
            Fgt.map_id G)).trans <|
      Category.comp_id c
  have hBin {P Q : TauCeti.ClosedSubgroupScheme G}
      (hP : HodgeAtoms.Offline.circleImageContained H n b D P)
      (hQ : HodgeAtoms.Offline.circleImageContained H n b D Q) :
      ∃ R : TauCeti.ClosedSubgroupScheme G,
        HodgeAtoms.Offline.circleImageContained H n b D R ∧ R.1 ≤ P.1 ∧ R.1 ≤ Q.1 := by
    obtain ⟨R, hReq, hRimg⟩ := finite_intersection H P Q
      (Set.range (HodgeAtoms.Offline.circleActionRealSchemePoint H n b D)) hP hQ
    refine ⟨R, hRimg, ?_, ?_⟩
    · rw [hReq]
      simpa [Subobject.mk_arrow] using
        Subobject.mk_le_mk_of_comm (f₂ := P.1.arrow) (pullback.fst P.1.arrow Q.1.arrow) rfl
    · rw [hReq]
      simpa [Subobject.mk_arrow] using
        Subobject.mk_le_mk_of_comm
          (f₁ := pullback.fst P.1.arrow Q.1.arrow ≫ P.1.arrow)
          (f₂ := Q.1.arrow) (pullback.snd P.1.arrow Q.1.arrow) pullback.condition.symm
  let Fam := {P : TauCeti.ClosedSubgroupScheme G //
    HodgeAtoms.Offline.circleImageContained H n b D P}
  have : Nonempty Fam := ⟨⟨top, hTop⟩⟩
  let Caut : Set ((ℝ ⊗[ℚ] H) ≃ₗ[ℝ] (ℝ ⊗[ℚ] H)) :=
    Set.range (HodgeAtoms.CircleAction.circle_action D)
  have hC :
      ∀ (i : Fam) (c : (ℝ ⊗[ℚ] H) ≃ₗ[ℝ] (ℝ ⊗[ℚ] H)), c ∈ Caut →
        ∃ q : (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
            Fgt.obj (Subobject.underlying.obj (i.1).val),
          q ≫ Fgt.map (Subobject.arrow (i.1).val) =
            (TauCeti.GeneralLinear.schemePointsMulEquiv
              (R := ℚ) (n := n) (A := ℝ)).symm
              ((Algebra.TensorProduct.basis ℝ b).toGL c) := by
    intro i c hc
    obtain ⟨z, rfl⟩ := hc
    simpa [HodgeAtoms.Offline.circleActionRealSchemePoint, Fgt] using
      i.2 (HodgeAtoms.Offline.circleActionRealSchemePoint H n b D z) ⟨z, rfl⟩
  obtain ⟨s, hsNe, hsEq⟩ :=
    exists_finite_nonempty_subfamily_same_intersection H Caut (fun i : Fam => i.1) hC
  have hList : ∀ l : List Fam, l ≠ [] →
      ∃ R : TauCeti.ClosedSubgroupScheme G,
        HodgeAtoms.Offline.circleImageContained H n b D R ∧
          ∀ i, i ∈ l → R.1 ≤ i.1.val := by
    intro l
    induction l with
    | nil =>
        intro h
        exact (h rfl).elim
    | cons a t ih =>
        intro _
        cases t with
        | nil =>
            refine ⟨a.1, a.2, ?_⟩
            intro i hi
            simp at hi
            subst hi
            exact le_rfl
        | cons b rest =>
            obtain ⟨R0, hR0img, hR0le⟩ := ih (List.cons_ne_nil b rest)
            obtain ⟨R, hRimg, hle0, hlea⟩ := hBin hR0img a.2
            refine ⟨R, hRimg, ?_⟩
            intro i hi
            rw [List.mem_cons] at hi
            rcases hi with rfl | hi
            · exact hlea
            · exact hle0.trans (hR0le i hi)
  have hsList : s.val.toList ≠ [] := by
    intro hnil
    obtain ⟨i, hi⟩ := hsNe
    have : i ∈ s.val.toList := (Multiset.mem_toList).2 hi
    simp [hnil] at this
  obtain ⟨R, hRimg, hRle⟩ := hList s.val.toList hsList
  have hRleS : ∀ i, i ∈ s → R.1 ≤ i.1.val := by
    intro i hi
    exact hRle i ((Multiset.mem_toList).2 hi)
  have hMin (Q : TauCeti.ClosedSubgroupScheme G)
      (hQ : HodgeAtoms.Offline.circleImageContained H n b D Q) : R.1 ≤ Q.1 := by
    let T := Fgt.obj (Subobject.underlying.obj R.1)
    let f := Fgt.map R.1.arrow
    have hFin : ∀ i, i ∈ s →
        ∃ q : T ⟶ Fgt.obj (Subobject.underlying.obj i.1.val),
          q ≫ Fgt.map (Subobject.arrow i.1.val) = f := by
      intro i hi
      refine ⟨Fgt.map (Subobject.ofLE R.1 i.1.val (hRleS i hi)), ?_⟩
      rw [← Fgt.map_comp, Subobject.ofLE_arrow]
    have hAll := (hsEq T f).2 hFin
    obtain ⟨q, hq⟩ := hAll ⟨Q, hQ⟩
    let RX := Subobject.underlying.obj R.1
    let QX := Subobject.underlying.obj Q.1
    let iQ : QX.X ⟶ G.X := Q.1.arrow.hom.hom
    let iR : RX.X ⟶ G.X := R.1.arrow.hom.hom
    have hq0 := by simpa [f, Fgt, Grp.forget_map] using hq
    have hq' : q ≫ iQ = iR := hq0
    have hmono : Mono iQ := by
      have : IsClosedImmersion iQ.left := TauCeti.ClosedSubgroupScheme.isClosedImmersion_arrow Q
      exact Over.mono_of_mono_left iQ
    have hone : MonObj.one (X := RX.X) ≫ q = MonObj.one (X := QX.X) := by
      apply (cancel_mono iQ).1
      exact
        (Category.assoc (MonObj.one (X := RX.X)) q iQ).trans <|
        (congrArg (fun k => MonObj.one (X := RX.X) ≫ k) hq').trans <|
        (IsMonHom.one_hom iR).trans (IsMonHom.one_hom iQ).symm
    have hmul : MonObj.mul (X := RX.X) ≫ q =
        MonoidalCategoryStruct.tensorHom q q ≫ MonObj.mul (X := QX.X) := by
      apply (cancel_mono iQ).1
      exact
        (Category.assoc (MonObj.mul (X := RX.X)) q iQ).trans <|
        (congrArg (fun k => MonObj.mul (X := RX.X) ≫ k) hq').trans <|
        (IsMonHom.mul_hom iR).trans <|
        (congrArg (fun k => MonoidalCategoryStruct.tensorHom k k ≫ MonObj.mul (X := G.X))
            hq'.symm).trans <|
        (congrArg (fun k => k ≫ MonObj.mul (X := G.X))
            (MonoidalCategory.tensorHom_comp_tensorHom q q iQ iQ).symm).trans <|
        (Category.assoc (MonoidalCategoryStruct.tensorHom q q)
            (MonoidalCategoryStruct.tensorHom iQ iQ) (MonObj.mul (X := G.X))).trans <|
        (congrArg (fun k => MonoidalCategoryStruct.tensorHom q q ≫ k)
            (IsMonHom.mul_hom iQ).symm).trans <|
        (Category.assoc (MonoidalCategoryStruct.tensorHom q q)
            (MonObj.mul (X := QX.X)) iQ).symm
    refine Subobject.le_of_comm (Grp.homMk'' q hone hmul) ?_
    apply Grp.hom_ext
    simpa [Grp.homMk''_hom_hom, Grp.comp_hom_hom, hq']
  refine existsUnique_of_exists_of_unique ⟨R, hRimg, hMin⟩ ?_
  intro P Q hP hQ
  exact Subtype.ext (le_antisymm (hP.2 Q hQ.1) (hQ.2 P hP.1))

end HodgeAtoms

end
