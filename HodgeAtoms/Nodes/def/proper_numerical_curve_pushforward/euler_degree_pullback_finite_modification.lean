module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

/-- On a proper curve over `k`, the Euler-characteristic degree of an invertible sheaf `L` is
`χ(L) - χ(𝒪_X)`, with `χ(M) = dim_k H⁰(X, M) - dim_k H¹(X, M)`. This degree is invariant under
pullback along a finite modification of curves over `k`. -/
@[blueprint "euler_degree_pullback_finite_modification"]
theorem eulerDegree_pullback_of_isModification
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [X.IsCurveOver k] [Y.IsCurveOver k]
    (f : Y ⟶ X) [IsFinite f] [IsModification f] [f.IsOver (Spec (.of k))]
    (L : InvertibleSheaf X) :
    ((InvertibleSheaf.pullback f).obj L).eulerDegree k = L.eulerDegree k := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsCurveOver.isNoetherian k Y
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hdim : topologicalKrullDim X ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_topologicalKrullDim_preimage_le _).mpr fun _ ↦
      Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans (by simpa using hdim)
  have : RelativeDimensionLE 1 (Y ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_topologicalKrullDim_preimage_le _).mpr fun _ ↦
      Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans
        (by simpa using (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := Y) k).le)
  have hL0 : FiniteDimensional k (Cohomology L.obj 0) :=
    L.finiteDimensional_cohomology_of_isIntegral k (i := 0) (by norm_num)
  have hL1 : FiniteDimensional k (Cohomology L.obj 1) :=
    L.finiteDimensional_cohomology_of_isIntegral k (i := 1) (by norm_num)
  have hfL0 : FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback f).obj L).obj 0) :=
    ((InvertibleSheaf.pullback f).obj L).finiteDimensional_cohomology_of_isIntegral k (i := 0)
      (by norm_num)
  have hfL1 : FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback f).obj L).obj 1) :=
    ((InvertibleSheaf.pullback f).obj L).finiteDimensional_cohomology_of_isIntegral k (i := 1)
      (by norm_num)
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let φ : OX ⟶ (Scheme.Modules.pushforward f).obj OY :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : Mono φ := (Scheme.Hom.mono_unitToPushforwardObjUnit f)
  have hS : (ShortComplex.cokernelSequence φ).ShortExact := TauCeti.cokernelSequence_shortExact φ
  let Q : X.Modules := cokernel φ
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hEL : E.obj = L.obj := by
    simp [E]
  have hL_locfree : L.obj.IsLocallyFree := by
    rw [← hEL]
    exact E.property.1
  have hL_fintype : L.obj.IsFiniteType := by
    have : E.obj.IsFinitePresentation := E.property.2
    rw [← hEL]
    infer_instance
  have hSL : ((ShortComplex.cokernelSequence φ).map (tensorLeft L.obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft L.obj hS
  -- 1. `L.obj ⊗ O_X ≅ L.obj`
  let e1 : L.obj ⊗ OX ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  -- 2. `L.obj ⊗ f_* O_Y ≅ f_* (f^* L)`
  let e2 : L.obj ⊗ (Scheme.Modules.pushforward f).obj OY ≅
      (Scheme.Modules.pushforward f).obj ((InvertibleSheaf.pullback f).obj L).obj :=
    eqToIso (congrArg (fun M ↦ L.obj ⊗ (Scheme.Modules.pushforward f).obj M)
        (TauCeti.SheafOfModules.tensorUnit_eq Y.sheaf).symm) ≪≫
      eqToIso (congrArg (· ⊗ (Scheme.Modules.pushforward f).obj (𝟙_ Y.Modules)) hEL.symm) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E ≪≫
      (Scheme.Modules.pushforward f).mapIso
        (eqToIso (InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj f L))
  -- 3. `L.obj ⊗ Q ≅ Q` because `Q` is pushed forward from the Artinian conductor subscheme `Z`.
  let Z : Scheme.{u} := f.conductor.subscheme
  let i : Z ⟶ X := f.conductor.subschemeι
  let G : Z.Modules := (Scheme.Modules.pullback i).obj Q
  have : IsArtinianScheme Z := f.isArtinianScheme_conductor_subscheme hdim
  have eQ : Q ≅ (Scheme.Modules.pushforward i).obj G := f.cokernelUnitToPushforwardIsoPushforward
  have htriv_i : LineBundleClass.mk ((InvertibleSheaf.pullback i).obj L) =
      LineBundleClass.mk (InvertibleSheaf.trivial Z) := by
    rw [LineBundleClass.mk_trivial]
    exact LineBundleClass.eq_one_of_discreteTopology _
  obtain ⟨e_iL⟩ := LineBundleClass.mk_eq_mk_iff.mp htriv_i
  let e_triv : ((FiniteLocallyFreeSheaf.pullback i).obj E).obj ≅ 𝟙_ Z.Modules :=
    eqToIso (InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj i L) ≪≫
      e_iL ≪≫ InvertibleSheaf.trivialObjIsoUnit Z
  let eLQ : L.obj ⊗ Q ≅ Q :=
    whiskerLeftIso L.obj eQ ≪≫
      eqToIso (congrArg (· ⊗ (Scheme.Modules.pushforward i).obj G) hEL.symm) ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i E).app G ≪≫
      (Scheme.Modules.pushforward i).mapIso (whiskerRightIso e_triv G ≪≫ λ_ G) ≪≫
      eQ.symm
  have hQ1 : Subsingleton (Cohomology (L.obj ⊗ Q) 1) := by
    have : Subsingleton (Cohomology Q 1) :=
      f.subsingleton_cohomology_succ_cokernel_unitToPushforwardObjUnit hdim 0
    exact (cohomologyBaseLinearEquivOfIso k eLQ 1).toEquiv.subsingleton
  have hQχ : eulerCharBelow k X (L.obj ⊗ Q) 2 =
      (Module.finrank k Γ(Q, ⊤) : ℤ) := by
    rw [eulerCharBelow_congr k eLQ 2]
    exact f.eulerCharBelow_cokernel_unitToPushforwardObjUnit k hdim 1
  -- Pushforward preserves cohomology of `f^* L` because `f` is affine and `f^* L` is quasi-coherent.
  have hqcoh : ((InvertibleSheaf.pullback f).obj L).obj.IsQuasicoherent := by
    have : (((FiniteLocallyFreeSheaf.pullback f).obj E).obj).IsQuasicoherent :=
      ((FiniteLocallyFreeSheaf.toQuasicoherent Y).obj _).property
    rw [show ((FiniteLocallyFreeSheaf.pullback f).obj E).obj = ((InvertibleSheaf.pullback f).obj L).obj from
      InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj f L] at this
    exact this
  have hpush_fd (m : ℕ) (hm : m < 2) :
      FiniteDimensional k (Cohomology (L.obj ⊗ (Scheme.Modules.pushforward f).obj OY) m) := by
    have hfm : FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback f).obj L).obj m) := by
      interval_cases m <;> assumption
    have hpushm : FiniteDimensional k
        (Cohomology ((Scheme.Modules.pushforward f).obj ((InvertibleSheaf.pullback f).obj L).obj) m) :=
      Module.Finite.equiv (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k _ m).symm
    exact (finiteDimensional_cohomology_congr k e2 m).mpr hpushm
  have hpushχ : eulerCharBelow k X (L.obj ⊗ (Scheme.Modules.pushforward f).obj OY) 2 =
      eulerCharBelow k Y ((InvertibleSheaf.pullback f).obj L).obj 2 := by
    rw [eulerCharBelow_congr k e2 2, eulerCharBelow_two, eulerCharBelow_two,
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k _ 0).finrank_eq,
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k _ 1).finrank_eq]
  have hLχ : eulerCharBelow k X (L.obj ⊗ OX) 2 = eulerCharBelow k X L.obj 2 :=
    eulerCharBelow_congr k e1 2
  have hadd : eulerCharBelow k X (L.obj ⊗ (Scheme.Modules.pushforward f).obj OY) 2 =
      eulerCharBelow k X (L.obj ⊗ OX) 2 + eulerCharBelow k X (L.obj ⊗ Q) 2 := by
    have h1 : ∀ m < 2, 0 < m → FiniteDimensional k (Cohomology (L.obj ⊗ OX) m) := by
      intro m hm hm0
      have hm1 : m = 1 := by omega
      subst hm1
      exact (finiteDimensional_cohomology_congr k e1 1).mpr hL1
    have hδ : cohomologyδBaseLinear k X hSL 1 2 rfl = 0 := by
      ext x
      have hx : x = 0 := hQ1.elim x 0
      simp [hx]
    exact eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k hSL 1 h1 hpush_fd hδ
  have htriv : eulerCharBelow k Y (InvertibleSheaf.trivial Y).obj 2 =
      eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 + (Module.finrank k Γ(Q, ⊤) : ℤ) :=
    Scheme.eulerCharBelow_trivial_of_isModification k f
  rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def]
  linarith

end HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
