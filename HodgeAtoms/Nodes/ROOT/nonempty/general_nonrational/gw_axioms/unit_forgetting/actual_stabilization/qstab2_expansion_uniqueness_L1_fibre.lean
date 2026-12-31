module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1.api
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.HilbertCycleOfClosedImmersion
public import Mathlib.AlgebraicGeometry.Normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_pushforward_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The ideal sheaf of the `i`-th marking of a pointed prestable family commutes with base change:
the kernel of the marking of the pulled-back family is the inverse image of the kernel of the
marking along the projection from the pullback total space. -/
theorem markingPullback_ker {S T : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
    (g : T ⟶ S) (i : Fin n) :
    ((P.pullback g).marking i).ker = (P.marking i).ker.comap (pullback.fst P.toBase g) := by
  exact IsPullback.ker_eq_comap_of_comp_eq_id (IsPullback.of_hasPullback P.toBase g)
    (P.marking_comp_toBase i) ((P.pullback g).marking_comp_toBase i) (P.pullback_marking_fst g i)

/-- The marking line bundle of a pointed prestable family commutes with base change: the pullback
of the marking line bundle to the pulled-back family is the marking line bundle of the latter. -/
theorem pullback_markingSectionLineBundle_iso {S T : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (g : T ⟶ S) (i : Fin n) :
    Nonempty ((InvertibleSheaf.pullback (pullback.fst P.toBase g)).obj
        (markingSectionLineBundle P i) ≅ markingSectionLineBundle (P.pullback g) i) := by
  have hI : (P.marking i).ker.IsEffectiveCartier :=
    (P.isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier
  have hI' : ((P.pullback g).marking i).ker.IsEffectiveCartier :=
    ((P.pullback g).isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier
  have hker : ((P.pullback g).marking i).ker = (P.marking i).ker.comap (pullback.fst P.toBase g) :=
    markingPullback_ker P g i
  have hI'' : ((P.marking i).ker.comap (pullback.fst P.toBase g)).IsEffectiveCartier :=
    hker ▸ hI'
  have hL : LineBundleClass.mk
      ((InvertibleSheaf.pullback (pullback.fst P.toBase g)).obj (markingSectionLineBundle P i)) =
      (LineBundleClass.mk
        ((InvertibleSheaf.pullback (pullback.fst P.toBase g)).obj hI.toInvertibleSheaf))⁻¹ := by
    rw [markingSectionLineBundle_def]
    rw [← LineBundleClass.pullback_mk]
    rw [← LineBundleClass.inv_mk]
    rw [LineBundleClass.pullback_inv, LineBundleClass.pullback_mk]
  have htoIso : hI''.toInvertibleSheaf = hI'.toInvertibleSheaf := by
    apply ObjectProperty.FullSubcategory.ext
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    rw [hker]
    rfl
  have hM : (LineBundleClass.mk
        ((InvertibleSheaf.pullback (pullback.fst P.toBase g)).obj hI.toInvertibleSheaf))⁻¹ =
      (LineBundleClass.mk hI''.toInvertibleSheaf)⁻¹ := by
    rw [← LineBundleClass.pullback_mk,
      AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf hI hI'']
  have hR : (LineBundleClass.mk hI''.toInvertibleSheaf)⁻¹ =
      LineBundleClass.mk (markingSectionLineBundle (P.pullback g) i) := by
    rw [markingSectionLineBundle_def, ← LineBundleClass.inv_mk]
    rw [htoIso]
    rfl
  have hclass := hL.trans (hM.trans hR)
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  exact ⟨ObjectProperty.isoMk _ e⟩

/-- Over a field, the marking line bundle of a pointed prestable family has Euler-characteristic
degree one: the marking is a Cartier divisor mapping isomorphically to the base point. -/
theorem eulerDegree_markingSectionLineBundle_eq_one {K : Type u} [Field K] {n : ℕ}
    (D : PointedPrestableFamily (Spec (.of K)) n) (i : Fin n) :
    InvertibleSheaf.eulerDegree K (markingSectionLineBundle D i) = 1 := by
  letI : D.total.Over (Spec (.of K)) := ⟨D.toBase⟩
  rw [markingSectionLineBundle_def]
  rw [← LineBundleClass.eulerDegree_mk]
  rw [← LineBundleClass.inv_mk]
  have hsec : (D.marking i) ≫ D.toBase = 𝟙 (Spec (.of K)) := D.marking_comp_toBase i
  have hinv : (Stacks.Chow.HilbertCycleDatum.kerSubschemeIso (D.marking i)).inv =
      (D.marking i).ker.subschemeι ≫ D.toBase := by
    have h := Stacks.Chow.HilbertCycleDatum.kerSubschemeIso_hom_subschemeι (D.marking i)
    calc (Stacks.Chow.HilbertCycleDatum.kerSubschemeIso (D.marking i)).inv
        = (Stacks.Chow.HilbertCycleDatum.kerSubschemeIso (D.marking i)).inv ≫
            𝟙 (Spec (.of K)) := (Category.comp_id _).symm
      _ = (Stacks.Chow.HilbertCycleDatum.kerSubschemeIso (D.marking i)).inv ≫
            (D.marking i) ≫ D.toBase := by rw [hsec]
      _ = (Stacks.Chow.HilbertCycleDatum.kerSubschemeIso (D.marking i)).inv ≫
            ((Stacks.Chow.HilbertCycleDatum.kerSubschemeIso (D.marking i)).hom ≫
              (D.marking i).ker.subschemeι) ≫ D.toBase := by rw [h]
      _ = (D.marking i).ker.subschemeι ≫ D.toBase := by
            rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  haveI hiso_sub : IsIso ((D.marking i).ker.subschemeι ≫ D.total ↘ Spec (.of K)) := by
    have hfun : (D.total ↘ Spec (.of K)) = D.toBase := rfl
    rw [hfun, ← hinv]
    infer_instance
  have hproper : IsProper (D.total ↘ Spec (.of K)) := by
    show IsProper D.toBase
    infer_instance
  haveI : IsProper (D.total ↘ Spec (.of K)) := hproper
  haveI : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial D.total).obj 0) :=
    finiteDimensional_cohomology_of_isProper K D.total (InvertibleSheaf.trivial D.total).obj 0
  haveI : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial D.total).obj 1) :=
    finiteDimensional_cohomology_of_isProper K D.total (InvertibleSheaf.trivial D.total).obj 1
  exact AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso
    (k := K) (I := (D.marking i).ker) (D.isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier

/-- The marking line bundle of a pointed prestable family restricts to a fibre over a field-valued
point with Euler-characteristic degree one. -/
theorem eulerDegree_pullback_fibre_markingSectionLineBundle {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n)
    (K : Type u) [Field K] (b : Spec (.of K) ⟶ S) :
    letI : (pullback P.toBase b).Over (Spec (.of K)) := ⟨pullback.snd P.toBase b⟩
    InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback (pullback.fst P.toBase b)).obj
        (markingSectionLineBundle P i)) = 1 := by
  letI : (pullback P.toBase b).Over (Spec (.of K)) := ⟨pullback.snd P.toBase b⟩
  obtain ⟨hiso⟩ := pullback_markingSectionLineBundle_iso P b i
  have hiso' : ((InvertibleSheaf.pullback (pullback.fst P.toBase b)).obj
        (markingSectionLineBundle P i)).obj ≅
      (markingSectionLineBundle (P.pullback b) i).obj :=
    ⟨hiso.hom.hom, hiso.inv.hom, ObjectProperty.isoHom_inv_id_hom hiso,
      ObjectProperty.isoInv_hom_id_hom hiso⟩
  rw [InvertibleSheaf.eulerDegree_congr K hiso']
  exact eulerDegree_markingSectionLineBundle_eq_one (P.pullback b) i


/-- On the normalization of an irreducible component of a fibre, the pulled-back marking line
bundle has Euler-characteristic degree equal to the number of points of the normalization over the
marking of the fibre. -/
theorem eulerDegree_pullback_normalization_markingSectionLineBundle {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n)
    (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ S)
    (v : Set ↥(pullback P.toBase b)) (hv : v ∈ irreducibleComponents ↥(pullback P.toBase b)) :
    letI : (pullback P.toBase b).Over (Spec (.of K)) := ⟨pullback.snd P.toBase b⟩
    let g := (pullback P.toBase b).fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd P.toBase b⟩
    InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
        ((InvertibleSheaf.pullback (pullback.fst P.toBase b)).obj
          (markingSectionLineBundle P i))) =
      ({x : g.normalization | ν x ∈ Set.range ((P.pullback b).marking i)}.ncard : ℤ) := by
  intro g ν
  letI : (pullback P.toBase b).Over (Spec (.of K)) := ⟨pullback.snd P.toBase b⟩
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd P.toBase b⟩
  obtain ⟨hiso⟩ := pullback_markingSectionLineBundle_iso P b i
  -- the bundle on `g.normalization` identified with the marking bundle of the fibre family
  have hcomp : ((InvertibleSheaf.pullback ν).obj
        ((InvertibleSheaf.pullback (pullback.fst P.toBase b)).obj
          (markingSectionLineBundle P i))) ≅
      (InvertibleSheaf.pullback ν).obj (markingSectionLineBundle (P.pullback b) i) :=
    (InvertibleSheaf.pullback ν).mapIso hiso
  have hcongr := InvertibleSheaf.eulerDegree_congr K
    (⟨hcomp.hom.hom, hcomp.inv.hom, ObjectProperty.isoHom_inv_id_hom hcomp,
      ObjectProperty.isoInv_hom_id_hom hcomp⟩ :
      (((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst P.toBase b)).obj
            (markingSectionLineBundle P i))).obj) ≅
        ((InvertibleSheaf.pullback ν).obj (markingSectionLineBundle (P.pullback b) i)).obj)
  rw [hcongr]
  exact eulerDegree_markingSectionLineBundle_normalization (P.pullback b) i v hv

/-- The pulled-back marking line bundle on the normalization of an irreducible component of a
fibre has nonnegative Euler-characteristic degree. -/
theorem nonneg_eulerDegree_pullback_normalization_markingSectionLineBundle {S : Scheme.{u}}
    {n : ℕ} (P : PointedPrestableFamily S n) (i : Fin n)
    (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ S)
    (v : Set ↥(pullback P.toBase b)) (hv : v ∈ irreducibleComponents ↥(pullback P.toBase b)) :
    letI : (pullback P.toBase b).Over (Spec (.of K)) := ⟨pullback.snd P.toBase b⟩
    let g := (pullback P.toBase b).fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd P.toBase b⟩
    0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
        ((InvertibleSheaf.pullback (pullback.fst P.toBase b)).obj
          (markingSectionLineBundle P i))) := by
  intro g ν
  letI : (pullback P.toBase b).Over (Spec (.of K)) := ⟨pullback.snd P.toBase b⟩
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd P.toBase b⟩
  rw [eulerDegree_pullback_normalization_markingSectionLineBundle P i K b v hv]
  exact Int.natCast_nonneg _


/-- The direct image, along the structure morphism, of the marking line bundle of a genus-zero
pointed prestable family is finite locally free of rank 2, commutes with base change, and its
counit is an epimorphism. -/
theorem pushforward_markingSectionLineBundle {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n) (hgenus : HodgeAtoms.Stack.GenusZero P.toBase) :
    let L := markingSectionLineBundle P i
    let F := (Scheme.Modules.pushforward P.toBase).obj L.obj
    (∃ hF : Scheme.Modules.isFiniteLocallyFree _ F,
      FiniteLocallyFreeSheaf.isConstantRank S 2 ⟨F, hF⟩) ∧
    (∀ (T : Scheme.{u}) (g : T ⟶ S),
      IsIso ((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := P.toBase) (g := g)))).app L.obj)) ∧
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction P.toBase).counit.app L.obj) := by
  intro L F
  refine genusZero_pushforward_baseChange (X := P.total) (S := S) P.toBase hgenus L 1 ?_
  intro K _ _ b
  letI : (pullback P.toBase b).Over (Spec (.of K)) := ⟨pullback.snd P.toBase b⟩
  exact ⟨eulerDegree_pullback_fibre_markingSectionLineBundle P i K b,
    fun v hv => nonneg_eulerDegree_pullback_normalization_markingSectionLineBundle P i K b v hv⟩

end HodgeAtoms
