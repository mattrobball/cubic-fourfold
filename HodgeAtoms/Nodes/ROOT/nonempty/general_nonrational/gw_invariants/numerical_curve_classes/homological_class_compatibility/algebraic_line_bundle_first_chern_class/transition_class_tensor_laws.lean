module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3.cechCocycleClass_eq_extClass
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Topology.VectorBundle.Core.Congr
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Dual
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechPair_cechCochainOfPairs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3_public.cechD_neg_eq_zero_of_pairs

public noncomputable section

open Bundle HodgeAtoms Set CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

section ModelFiber

variable {𝕜 B F G ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

private theorem VectorBundleCore.isContMDiff_changeModel
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    [TopologicalSpace HB] [ChartedSpace HB B] {I : ModelWithCorners 𝕜 EB HB} {n : ℕ∞ω}
    (Z : VectorBundleCore 𝕜 B F ι) (e : F ≃L[𝕜] G) [Z.IsContMDiff I n] :
    (Z.congrModel e).IsContMDiff I n where
  contMDiffOn_coordChange i j := by
    have h : ContMDiffOn I (𝓘(𝕜, G →L[𝕜] G)) n
        (fun x => e.toContinuousLinearMap.comp
          ((Z.coordChange i j x).comp e.symm.toContinuousLinearMap))
        (Z.baseSet i ∩ Z.baseSet j) :=
      contMDiffOn_const.clm_comp ((Z.contMDiffOn_coordChange I i j).clm_comp contMDiffOn_const)
    rw [VectorBundleCore.baseSet_congrModel, VectorBundleCore.baseSet_congrModel]
    refine h.congr ?_
    intro x _
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      VectorBundleCore.coordChange_congrModel_apply]

/-- Present a scalar-model line bundle as a finite-rank core in singleton coordinates. -/
@[expose]
def lineBundleFiniteRankCore (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (L : B → Type*) [∀ x, AddCommMonoid (L x)] [∀ x, Module 𝕜 (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace 𝕜 L)]
    [FiberBundle 𝕜 L] [VectorBundle 𝕜 𝕜 L] : TauCeti.FiniteRankBundleCore 𝕜 B :=
  let Z := (TauCeti.pointIndexedCore 𝕜 𝕜 L).congrModel
    (ContinuousLinearEquiv.piUnique 𝕜 (fun _ : Fin 1 => 𝕜)).symm
  TauCeti.FiniteRankBundleCore.ofBundle 𝕜 1 Z.Fiber

-- The preferred trivializations of the reconstructed bundle recover the transported
-- coordinate changes on their common domain.
private theorem lineBundleFiniteRankCore_coordChange (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (L : B → Type*) [∀ x, AddCommMonoid (L x)] [∀ x, Module 𝕜 (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace 𝕜 L)]
    [FiberBundle 𝕜 L] [VectorBundle 𝕜 𝕜 L] (i j x : B)
    (hx : x ∈ (trivializationAt 𝕜 L i).baseSet ∩ (trivializationAt 𝕜 L j).baseSet) :
    let e := ContinuousLinearEquiv.piUnique 𝕜 (fun _ : Fin 1 => 𝕜)
    (lineBundleFiniteRankCore 𝕜 L).core.coordChange i j x =
      ((TauCeti.pointIndexedCore 𝕜 𝕜 L).congrModel e.symm).coordChange i j x := by
  let Z := (TauCeti.pointIndexedCore 𝕜 𝕜 L).congrModel
    (ContinuousLinearEquiv.piUnique 𝕜 (fun _ : Fin 1 => 𝕜)).symm
  have hindex (b : B) : Z.indexAt b = b := by
    rw [VectorBundleCore.indexAt_congrModel]
    exact TauCeti.pointIndexedCore_indexAt 𝕜 𝕜 L b
  have hbase (b : B) :
      (trivializationAt (Fin 1 → 𝕜) Z.Fiber b).baseSet = (trivializationAt 𝕜 L b).baseSet := by
    rw [Z.trivializationAt, ← Z.localTrivAt_def, hindex, ← Z.baseSet_at,
      VectorBundleCore.baseSet_congrModel]
    rw [VectorBundleCore.baseSet_at, TauCeti.pointIndexedCore_localTriv_baseSet]
  have hx' : x ∈ (trivializationAt (Fin 1 → 𝕜) Z.Fiber i).baseSet ∩
      (trivializationAt (Fin 1 → 𝕜) Z.Fiber j).baseSet := by simpa only [hbase] using hx
  change (TauCeti.pointIndexedCore 𝕜 (Fin 1 → 𝕜) Z.Fiber).coordChange i j x = Z.coordChange i j x
  rw [TauCeti.pointIndexedCore_coordChange, Z.trivializationAt_coordChangeL hx', hindex, hindex]

end ModelFiber

open TauCeti.FiniteRankBundleCore (tensor dual)

variable (d : ℕ) (X : Type)
variable [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The rank-one core inherits complex-analytic transition maps from a
`ContMDiffVectorBundle` structure of class `ω` over the given complex charts. -/
private theorem lineBundleFiniteRankCore_isHolomorphic
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [hL : ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    (lineBundleFiniteRankCore ℂ L).core.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := by
  let h : (TauCeti.pointIndexedCore ℂ ℂ L).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    ⟨fun i j => by
      simp only [VectorBundleCore.baseSet_at, TauCeti.pointIndexedCore_localTriv_baseSet]
      refine (contMDiffOn_coordChangeL (IB := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
        (trivializationAt ℂ L i) (trivializationAt ℂ L j)).congr ?_
      intro x _
      exact TauCeti.pointIndexedCore_coordChange ℂ ℂ L i j x⟩
  let Z := (TauCeti.pointIndexedCore ℂ ℂ L).congrModel
    (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)).symm
  let hZ : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (TauCeti.pointIndexedCore ℂ ℂ L).isContMDiff_changeModel _
  change (TauCeti.pointIndexedCore ℂ (Fin 1 → ℂ) Z.Fiber).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω
  constructor
  intro i j
  simp only [VectorBundleCore.baseSet_at, TauCeti.pointIndexedCore_localTriv_baseSet]
  refine (contMDiffOn_coordChangeL (IB := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
    (trivializationAt (Fin 1 → ℂ) Z.Fiber i) (trivializationAt (Fin 1 → ℂ) Z.Fiber j)).congr ?_
  intro x _
  exact TauCeti.pointIndexedCore_coordChange ℂ (Fin 1 → ℂ) Z.Fiber i j x

/-- The product-transition core is holomorphic (`C^ω` coordinate changes). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.tensor_bundle_holomorphic"]
theorem tensorLineBundleCore_isHolomorphic
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
    (M : X → Type) [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)]
    [∀ x, TopologicalSpace (M x)] [TopologicalSpace (TotalSpace ℂ M)]
    [FiberBundle ℂ M] [VectorBundle ℂ ℂ M]
    [ContMDiffVectorBundle ω ℂ M 𝓘(ℂ, Fin d → ℂ)] :
    let Z := (tensor (lineBundleFiniteRankCore ℂ L) (lineBundleFiniteRankCore ℂ M)).core
    (Z.congrModel (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))).IsContMDiff
      𝓘(ℂ, Fin d → ℂ) ω := by
  have := ‹T2Space X›
  have := ‹SecondCountableTopology X›
  have := ‹IsManifold 𝓘(ℂ, Fin d → ℂ) ω X›
  let := lineBundleFiniteRankCore_isHolomorphic d X L
  let := lineBundleFiniteRankCore_isHolomorphic d X M
  exact (tensor (lineBundleFiniteRankCore ℂ L) (lineBundleFiniteRankCore ℂ M)).core
    |>.isContMDiff_changeModel _

/-- If the frames satisfy `s_i = g_ij s_j`, the class of the frame extension is the image of
`-g` under Oka's comparison `TopCat.Sheaf.cechToH`. Its degree-zero Čech differential is
`(δσ)_ij = σ_j - σ_i` on overlaps, and the frame lifts satisfy `σ_i - σ_j = f(g_ij)`.
The cochain `-g` represents the units `g_ij⁻¹` in additive notation. -/
theorem lineBundleClass_eq_cechToH
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
    {ι : Type} (U : ι → TopologicalSpace.Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i)
    (s : ∀ i, LocalFrame d X L (U i))
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of X) U
      ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj 1)
    (hs : ∀ i j (x : ↥(U i ⊓ U j)),
      (s i).toSection ⟨x.1, (inf_le_left : U i ⊓ U j ≤ U i) x.2⟩ =
        (((Additive.toMul (cechPair g i j) :
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
              (Opposite.op (U i ⊓ U j)))ˣ) :
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
            (Opposite.op (U i ⊓ U j))) x) •
          (s j).toSection ⟨x.1, (inf_le_right : U i ⊓ U j ≤ U j) x.2⟩)
    (hg : ∀ i j k,
      ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (CategoryTheory.homOfLE
          (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op (cechPair g i j) +
        ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (CategoryTheory.homOfLE
          (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
            le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair g j k) =
      ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (CategoryTheory.homOfLE
          (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
            le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair g i k)) :
    lineBundleClass d X L =
      TopCat.Sheaf.cechToH (X := TopCat.of X) (U := U) (top_unique fun x _ => Opens.mem_iSup.mpr (hU x))
        ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)) (-g)
        (cechD_neg_eq_zero_of_pairs (Y := TopCat.of X) U _ g hg) := by
      let Ostar := (CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of X))).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)
      let Fbundle : FrameExtension d X L :=
        Classical.choice (frameExtension_class_well_defined d X L).1
      have hclass : lineBundleClass d X L = Fbundle.shortExact.extClass :=
        lineBundleClass_eq_extClass d X L Fbundle
      have hdiff : ∀ i j,
          Fbundle.X.obj.map (homOfLE
              (inf_le_left : (U i ⊓ U j : Opens X) ≤ U i)).op
            (Fbundle.frameSection (U i) (s i)) -
          Fbundle.X.obj.map (homOfLE
              (inf_le_right : (U i ⊓ U j : Opens X) ≤ U j)).op
            (Fbundle.frameSection (U j) (s j)) =
          Fbundle.f.hom.app (op (U i ⊓ U j)) (cechPair g i j) := by
        intro i j
        set W : Opens X := U i ⊓ U j
        have hL : W ≤ U i := inf_le_left
        have hR : W ≤ U j := inf_le_right
        let siW : LocalFrame d X L W :=
          LocalFrame.mk (fun x => (s i).toSection (Opens.inclusion hL x)) (by
            let _ : ∀ x, AddCommGroup (L x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
            exact ((s i).isLocalFrameOn.mono hL).congr fun _ x hx => by
              have hxW : x ∈ W := hx
              have hxU : x ∈ U i := hL hxW
              simp only [hxW, hxU, ↓reduceDIte])
        let sjW : LocalFrame d X L W :=
          LocalFrame.mk (fun x => (s j).toSection (Opens.inclusion hR x)) (by
            let _ : ∀ x, AddCommGroup (L x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
            exact ((s j).isLocalFrameOn.mono hR).congr fun _ x hx => by
              have hxW : x ∈ W := hx
              have hxU : x ∈ U j := hR hxW
              simp only [hxW, hxU, ↓reduceDIte])
        have hsi := Fbundle.restrict_frame (U i) W hL (s i) siW (fun _ => rfl)
        have hsj := Fbundle.restrict_frame (U j) W hR (s j) sjW (fun _ => rfl)
        have hscale : ∀ x : W,
            siW.toSection x =
              (((Additive.toMul (cechPair g i j) :
                  ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op W))ˣ) :
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op W)) x) •
                sjW.toSection x := by
          intro x
          simpa using hs i j x
        have hsc := Fbundle.scale_frame W sjW siW (cechPair g i j) hscale
        rw [hsi, hsj, hsc, add_sub_cancel_right]
      let Scech := cechCocycleExtension Ostar U g
      have hmap : ∃ φ : Scech ⟶ ShortComplex.mk Fbundle.f Fbundle.g Fbundle.zero,
          φ.τ₁ = 𝟙 Ostar ∧ φ.τ₃ = 𝟙 _ := by
        let pack := cechCocyclePresheafData Ostar U g
        let J := Opens.grothendieckTopology (TopCat.of X)
        let localSec (V : Opens X) (p : pack.sections V) (i : ι) :
            Fbundle.X.obj.obj (op (V ⊓ U i)) :=
          p.1.1 • Fbundle.X.obj.map (homOfLE (inf_le_right : V ⊓ U i ≤ U i)).op
              (Fbundle.frameSection (U i) (s i)) +
            Fbundle.f.hom.app (op (V ⊓ U i)) (p.1.2 i)
        have hcover (V : Opens X) : V ≤ iSup fun i => V ⊓ U i := by
          intro x hx
          obtain ⟨i, hi⟩ := hU x
          exact Opens.mem_iSup.2 ⟨i, ⟨hx, hi⟩⟩
        have hcompat (V : Opens X) (p : pack.sections V) :
            TopCat.Presheaf.IsCompatible Fbundle.X.obj (fun i => V ⊓ U i)
              (fun i => localSec V p i) := by
          intro i j
          rw [Opens.infLELeft, Opens.infLERight]
          set Wi : Opens X := V ⊓ U i
          set Wj : Opens X := V ⊓ U j
          set T : Opens X := Wi ⊓ Wj
          have hTi : T ≤ Wi := inf_le_left
          have hTj : T ≤ Wj := inf_le_right
          have hUi : Wi ≤ U i := inf_le_right
          have hUj : Wj ≤ U j := inf_le_right
          have hTij : T ≤ U i ⊓ U j :=
            le_inf (hTi.trans hUi) (hTj.trans hUj)
          have hTS : T ≤ V ⊓ U i ⊓ U j :=
            inf_le_inf_left Wi (inf_le_right : Wj ≤ U j)
          let n : ℤ := p.1.1
          let ai : Ostar.obj.obj (op Wi) := p.1.2 i
          let aj : Ostar.obj.obj (op Wj) := p.1.2 j
          let σiT : Fbundle.X.obj.obj (op T) :=
            Fbundle.X.obj.map (homOfLE (hTi.trans hUi)).op (Fbundle.frameSection (U i) (s i))
          let σjT : Fbundle.X.obj.obj (op T) :=
            Fbundle.X.obj.map (homOfLE (hTj.trans hUj)).op (Fbundle.frameSection (U j) (s j))
          let aiT : Ostar.obj.obj (op T) := Ostar.obj.map (homOfLE hTi).op ai
          let ajT : Ostar.obj.obj (op T) := Ostar.obj.map (homOfLE hTj).op aj
          let gT : Ostar.obj.obj (op T) := Ostar.obj.map (homOfLE hTij).op (cechPair g i j)
          have hrestrict {A B C : Opens X} (hBA : B ≤ A) (hCB : C ≤ B)
              (σ : Fbundle.X.obj.obj (op A)) :
              Fbundle.X.obj.map (homOfLE hCB).op
                  (Fbundle.X.obj.map (homOfLE hBA).op σ) =
                Fbundle.X.obj.map (homOfLE (hCB.trans hBA)).op σ := by
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
            rfl
          have hf_nat {A B : Opens X} (h : B ≤ A) (t : Ostar.obj.obj (op A)) :
              Fbundle.X.obj.map (homOfLE h).op (Fbundle.f.hom.app (op A) t) =
                Fbundle.f.hom.app (op B) (Ostar.obj.map (homOfLE h).op t) := by
            have hnat := Fbundle.f.hom.naturality (homOfLE h).op
            have happ := DFunLike.congr_fun (congr_arg ConcreteCategory.hom hnat) t
            rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at happ
            exact happ.symm
          have lhs_eq :
              Fbundle.X.obj.map (homOfLE hTi).op (localSec V p i) =
                n • σiT + Fbundle.f.hom.app (op T) aiT := by
            simp only [localSec, σiT, aiT, n, ai]
            rw [map_add, map_zsmul, hrestrict hUi hTi, hf_nat hTi]
          have rhs_eq :
              Fbundle.X.obj.map (homOfLE hTj).op (localSec V p j) =
                n • σjT + Fbundle.f.hom.app (op T) ajT := by
            simp only [localSec, σjT, ajT, n, aj]
            rw [map_add, map_zsmul, hrestrict hUj hTj, hf_nat hTj]
          have hdiffT : σiT - σjT = Fbundle.f.hom.app (op T) gT := by
            have hdiffij := hdiff i j
            have hres := congr_arg (Fbundle.X.obj.map (homOfLE hTij).op) hdiffij
            simp only [map_sub, hf_nat hTij] at hres
            have hi_eq : homOfLE (hTi.trans hUi) =
                homOfLE (hTij.trans (inf_le_left : (U i ⊓ U j) ≤ U i)) :=
              Subsingleton.elim _ _
            have hj_eq : homOfLE (hTj.trans hUj) =
                homOfLE (hTij.trans (inf_le_right : (U i ⊓ U j) ≤ U j)) :=
              Subsingleton.elim _ _
            simp only [σiT, σjT, hi_eq, hj_eq]
            rw [← hrestrict inf_le_left hTij, ← hrestrict inf_le_right hTij]
            exact hres
          have hcocT : ajT - aiT = n • gT := by
            have hmem := p.2 i j
            have hres := congr_arg (Ostar.obj.map (homOfLE hTS).op) hmem
            simp only [map_add, map_zsmul] at hres
            have hom_apply {A B : Opens X} (h : B ≤ A) (t : Ostar.obj.obj (op A)) :
                (Ostar.obj.map (homOfLE h).op).hom t =
                  Ostar.obj.map (homOfLE h).op t := rfl
            have hOrestrict {A B C : Opens X} (hBA : B ≤ A) (hCB : C ≤ B)
                (t : Ostar.obj.obj (op A)) :
                Ostar.obj.map (homOfLE hCB).op
                    (Ostar.obj.map (homOfLE hBA).op t) =
                  Ostar.obj.map (homOfLE (hCB.trans hBA)).op t := by
              rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
              rfl
            simp only [hom_apply] at hres
            have hjV : (V ⊓ U i ⊓ U j : Opens X) ≤ V ⊓ U j :=
              le_inf (inf_le_left.trans inf_le_left) inf_le_right
            have hiV : (V ⊓ U i ⊓ U j : Opens X) ≤ V ⊓ U i := inf_le_left
            have hgV : (V ⊓ U i ⊓ U j : Opens X) ≤
                TopCat.Presheaf.cechOpen (X := TopCat.of X) U ![i, j] := by
              refine le_iInf fun a => ?_
              fin_cases a
              · exact inf_le_left.trans inf_le_right
              · exact inf_le_right
            have hj_eq : homOfLE (hTS.trans hjV) = homOfLE hTj := Subsingleton.elim _ _
            have hi_eq : homOfLE (hTS.trans hiV) = homOfLE hTi := Subsingleton.elim _ _
            have hg_eq :
                Ostar.obj.map (homOfLE (hTS.trans hgV)).op (g ![i, j]) = gT := by
              unfold gT cechPair
              rw [hOrestrict (show U i ⊓ U j ≤
                  TopCat.Presheaf.cechOpen (X := TopCat.of X) U ![i, j] by
                refine le_iInf fun a => ?_
                fin_cases a
                · exact inf_le_left
                · exact inf_le_right) hTij]
            rw [hOrestrict hjV hTS, hOrestrict hiV hTS, hOrestrict hgV hTS,
              hj_eq, hi_eq, hg_eq] at hres
            rw [sub_eq_iff_eq_add]
            convert hres.symm using 1
            abel
          rw [lhs_eq, rhs_eq]
          have hσ : σiT = σjT + Fbundle.f.hom.app (op T) gT := by
            rw [add_comm]
            exact sub_eq_iff_eq_add.mp hdiffT
          calc
            n • σiT + Fbundle.f.hom.app (op T) aiT
                = n • (σjT + Fbundle.f.hom.app (op T) gT) +
                    Fbundle.f.hom.app (op T) aiT := by
                  rw [hσ]
              _ = n • σjT + n • Fbundle.f.hom.app (op T) gT +
                    Fbundle.f.hom.app (op T) aiT := by
                  rw [smul_add]
              _ = n • σjT + Fbundle.f.hom.app (op T) (n • gT) +
                    Fbundle.f.hom.app (op T) aiT := by
                  rw [← map_zsmul (ConcreteCategory.hom (Fbundle.f.hom.app (op T)))]
              _ = n • σjT + (Fbundle.f.hom.app (op T) (n • gT) +
                    Fbundle.f.hom.app (op T) aiT) := by
                  rw [add_assoc]
              _ = n • σjT + Fbundle.f.hom.app (op T) (n • gT + aiT) := by
                  rw [← map_add (ConcreteCategory.hom (Fbundle.f.hom.app (op T)))]
              _ = n • σjT + Fbundle.f.hom.app (op T) ajT := by
                  rw [(sub_eq_iff_eq_add.mp hcocT).symm]
        let glued (V : Opens X) (p : pack.sections V) : Fbundle.X.obj.obj (op V) :=
          Classical.choose (TopCat.Sheaf.existsUnique_gluing'
            Fbundle.X (fun i => V ⊓ U i) V
            (fun i => homOfLE (inf_le_left : V ⊓ U i ≤ V)) (hcover V)
            (fun i => localSec V p i) (hcompat V p)).exists
        have hglue_spec (V : Opens X) (p : pack.sections V) (i : ι) :
            Fbundle.X.obj.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op (glued V p) =
              localSec V p i :=
          Classical.choose_spec (TopCat.Sheaf.existsUnique_gluing'
            Fbundle.X (fun i => V ⊓ U i) V
            (fun i => homOfLE (inf_le_left : V ⊓ U i ≤ V)) (hcover V)
            (fun i => localSec V p i) (hcompat V p)).exists i
        have hglue_uniq {V : Opens X} {p : pack.sections V}
            {t : Fbundle.X.obj.obj (op V)}
            (ht : ∀ i, Fbundle.X.obj.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op t =
              localSec V p i) :
            t = glued V p :=
          (TopCat.Sheaf.existsUnique_gluing'
            Fbundle.X (fun i => V ⊓ U i) V
            (fun i => homOfLE (inf_le_left : V ⊓ U i ≤ V)) (hcover V)
            (fun i => localSec V p i) (hcompat V p)).unique ht (hglue_spec V p)
        have hrestrict {A B C : Opens X} (hBA : B ≤ A) (hCB : C ≤ B)
            (σ : Fbundle.X.obj.obj (op A)) :
            Fbundle.X.obj.map (homOfLE hCB).op
                (Fbundle.X.obj.map (homOfLE hBA).op σ) =
              Fbundle.X.obj.map (homOfLE (hCB.trans hBA)).op σ := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl
        have hf_nat {A B : Opens X} (h : B ≤ A) (t : Ostar.obj.obj (op A)) :
            Fbundle.X.obj.map (homOfLE h).op (Fbundle.f.hom.app (op A) t) =
              Fbundle.f.hom.app (op B) (Ostar.obj.map (homOfLE h).op t) := by
          have hnat := Fbundle.f.hom.naturality (homOfLE h).op
          have happ := DFunLike.congr_fun (congr_arg ConcreteCategory.hom hnat) t
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at happ
          exact happ.symm
        have hloc_add (V : Opens X) (p q : pack.sections V) (i : ι) :
            localSec V (p + q) i = localSec V p i + localSec V q i := by
          simp only [localSec, AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
            add_zsmul, map_add]
          abel
        have hloc_zero (V : Opens X) (i : ι) : localSec V 0 i = 0 := by
          simp only [localSec, AddSubgroup.coe_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
            zero_zsmul, map_zero, add_zero]
        have hglue_nat {V W : Opens X} (hWV : W ≤ V) (p : pack.sections V) :
            Fbundle.X.obj.map (homOfLE hWV).op (glued V p) =
              glued W ((pack.presheaf.map (homOfLE hWV).op).hom p) := by
          apply hglue_uniq
          intro i
          rw [hrestrict hWV inf_le_left]
          have hpath :
              homOfLE ((inf_le_left : W ⊓ U i ≤ W).trans hWV) =
                homOfLE ((inf_le_inf_right (U i) hWV).trans
                  (inf_le_left : V ⊓ U i ≤ V)) :=
            Subsingleton.elim _ _
          rw [hpath, ← hrestrict inf_le_left (inf_le_inf_right (U i) hWV), hglue_spec]
          simp only [localSec, map_add, map_zsmul,
            hrestrict inf_le_right (inf_le_inf_right (U i) hWV),
            hf_nat (inf_le_inf_right (U i) hWV)]
          have hframe :
              homOfLE ((inf_le_inf_right (U i) hWV).trans
                  (inf_le_right : V ⊓ U i ≤ U i)) =
                homOfLE (inf_le_right : W ⊓ U i ≤ U i) :=
            Subsingleton.elim _ _
          rw [hframe]
          rfl
        let γ : pack.presheaf ⟶ Fbundle.X.obj :=
          { app := fun V => AddCommGrpCat.ofHom
              { toFun := fun p => glued V.unop p
                map_zero' := by
                  symm
                  apply hglue_uniq
                  intro i
                  rw [map_zero, hloc_zero]
                map_add' := fun p q => by
                  symm
                  apply hglue_uniq
                  intro i
                  rw [map_add, hglue_spec, hglue_spec, hloc_add] }
            naturality := by
              intro V W f
              have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
              rw [hf]
              refine AddCommGrpCat.ext fun p => ?_
              simp only [ConcreteCategory.hom_ofHom, ConcreteCategory.comp_apply,
                AddMonoidHom.coe_mk]
              exact (hglue_nat (leOfHom f.unop) p).symm }
        let lift : Ostar.obj ⟶ Ostar.obj ⋙ AddCommGrpCat.uliftFunctor.{0, 0} :=
          { app := fun V => AddCommGrpCat.ofHom AddEquiv.ulift.symm.toAddMonoidHom
            naturality := by intro V W h; rfl }
        let incl := lift ≫ pack.incl
        have hγ_incl : incl ≫ γ = Fbundle.f.hom := by
          refine NatTrans.ext (funext fun V => ?_)
          refine AddCommGrpCat.ext fun t => ?_
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom]
          symm
          apply hglue_uniq
          intro i
          rw [hf_nat inf_le_left]
          have hzero : ((incl.app V).hom t).1.1 = (0 : ℤ) := by
            dsimp [cechCocyclePresheafData]
            rfl
          have hcompᵢ : ((incl.app V).hom t).1.2 i =
              (Ostar.obj.map (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op).hom t := by
            dsimp [incl, lift, cechCocyclePresheafData]
            rfl
          simp only [localSec, hzero, hcompᵢ, zero_zsmul, zero_add]
        let Zpre := (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))
        let Z := (constantSheaf J AddCommGrpCat).obj (AddCommGrpCat.of (ULift.{0} ℤ))
        have hgf {V : Opens X} (a : Ostar.obj.obj (op V)) :
            Fbundle.g.hom.app (op V) (Fbundle.f.hom.app (op V) a) = 0 := by
          have hz : Fbundle.f.hom ≫ Fbundle.g.hom = 0 :=
            congr_arg (fun e => e.hom) Fbundle.zero
          have h0 : (Fbundle.f.hom ≫ Fbundle.g.hom).app (op V) = 0 := by
            rw [hz]; rfl
          rw [NatTrans.comp_app] at h0
          have happ := DFunLike.congr_fun (congr_arg ConcreteCategory.hom h0) a
          rw [ConcreteCategory.comp_apply] at happ
          exact happ
        have hunit (n : ℤ) (V : Opens X) :
            (toSheafify J Zpre).app (op V) (ULift.up n) =
              Z.obj.map (Limits.terminal.from V).op
                (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app
                    (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up n)) := by
          have hglob :
              ((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app
                  (AddCommGrpCat.of (ULift.{0} ℤ))) =
                (toSheafify J Zpre).app (op (⊤_ (Opens X))) := by
            rw [constantSheafAdj, Adjunction.comp_unit_app]
            have hpres :
                ((constantPresheafAdj AddCommGrpCat
                    (Limits.terminalIsTerminal : Limits.IsTerminal (⊤_ (Opens X)))).unit.app
                    (AddCommGrpCat.of (ULift.{0} ℤ))) =
                  𝟙 (AddCommGrpCat.of (ULift.{0} ℤ)) := by
              rw [constantPresheafAdj]
              rfl
            rw [hpres, Category.id_comp]
            rfl
          rw [hglob]
          have hnat := (toSheafify J Zpre).naturality (Limits.terminal.from V).op
          have happ := DFunLike.congr_fun (congr_arg ConcreteCategory.hom hnat) (ULift.up n)
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at happ
          have hconst : Zpre.map (Limits.terminal.from V).op = 𝟙 (Zpre.obj (op V)) := rfl
          rw [hconst] at happ
          rw [AddCommGrpCat.id_apply (Zpre.obj (op V)) (ULift.up n)] at happ
          exact happ
        have hγ_deg : γ ≫ Fbundle.g.hom = pack.degree ≫ toSheafify J Zpre := by
          refine NatTrans.ext (funext fun V => ?_)
          refine AddCommGrpCat.ext fun p => ?_
          rw [NatTrans.comp_app γ Fbundle.g.hom V,
            NatTrans.comp_app pack.degree (toSheafify J Zpre) V,
            ConcreteCategory.comp_apply (γ.app V) (Fbundle.g.hom.app V) p]
          conv_rhs =>
            change (toSheafify J Zpre).app V ((pack.degree.app V) p)
          have hdegp : (pack.degree.app V) p = ULift.up p.1.1 := by
            dsimp [cechCocyclePresheafData]
            rfl
          rw [hdegp]
          have hγp : (γ.app V) p = glued V.unop p := by
            rw [ConcreteCategory.hom_ofHom]
            rfl
          rw [hγp]
          apply TopCat.Sheaf.eq_of_locally_eq' Z (fun i => V.unop ⊓ U i) V.unop
            (fun i => homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)) (hcover V.unop)
          intro i
          have hgnat := Fbundle.g.hom.naturality
            (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op
          have hgl := DFunLike.congr_fun (congr_arg ConcreteCategory.hom hgnat) (glued V.unop p)
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hgl
          rw [← hgl, hglue_spec]
          have hznat := (toSheafify J Zpre).naturality
            (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op
          have hzl := DFunLike.congr_fun (congr_arg ConcreteCategory.hom hznat) (ULift.up p.1.1)
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hzl
          conv_rhs =>
            change (sheafify J Zpre).map
              (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op
              ((toSheafify J Zpre).app (op V.unop) (ULift.up p.1.1))
          rw [← hzl]
          have hconst :
              Zpre.map (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op =
                𝟙 (Zpre.obj (op (V.unop ⊓ U i))) := rfl
          rw [hconst]
          rw [AddCommGrpCat.id_apply (Zpre.obj (op (V.unop ⊓ U i))) (ULift.up p.1.1)]
          simp only [localSec]
          rw [map_add (ConcreteCategory.hom (Fbundle.g.hom.app (op (V.unop ⊓ U i)))),
            map_zsmul (ConcreteCategory.hom (Fbundle.g.hom.app (op (V.unop ⊓ U i)))),
            hgf, add_zero]
          have hrest := Fbundle.g.hom.naturality
            (homOfLE (inf_le_right : V.unop ⊓ U i ≤ U i)).op
          have hrs := DFunLike.congr_fun (congr_arg ConcreteCategory.hom hrest)
            (Fbundle.frameSection (U i) (s i))
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hrs
          rw [hrs, Fbundle.degree_one]
          have hterm :
              Z.obj.map (homOfLE (inf_le_right : V.unop ⊓ U i ≤ U i)).op
                  (Z.obj.map (Limits.terminal.from (U i)).op
                    (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app
                        (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1))) =
                Z.obj.map (Limits.terminal.from (V.unop ⊓ U i)).op
                  (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app
                      (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1)) := by
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
            exact congrArg (fun e =>
              (ConcreteCategory.hom (Z.obj.map e.op))
                (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app
                    (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1)))
              (Subsingleton.elim
                (homOfLE (inf_le_right : V.unop ⊓ U i ≤ U i) ≫ Limits.terminal.from (U i))
                (Limits.terminal.from (V.unop ⊓ U i)))
          rw [hterm, ← hunit]
          have hmul : (ULift.up p.1.1) =
              p.1.1 • (ULift.up (1 : ℤ) : ULift.{0} ℤ) := by
            apply ULift.ext
            simp
          rw [hmul]
          exact (map_zsmul
            (ConcreteCategory.hom ((toSheafify J Zpre).app (op (V.unop ⊓ U i))))
            p.1.1 (ULift.up (1 : ℤ))).symm
        refine ⟨{
          τ₁ := 𝟙 Ostar
          τ₂ := ObjectProperty.homMk (sheafifyLift J γ Fbundle.X.property)
          τ₃ := 𝟙 _
          comm₁₂ := by
            apply Sheaf.hom_ext
            change Fbundle.f.hom = Scech.f.hom ≫ sheafifyLift J γ Fbundle.X.property
            have hSf : Scech.f.hom = incl ≫ toSheafify J pack.presheaf := by
              dsimp [Scech, cechCocycleExtension, ObjectProperty.homMk, incl, lift]
              ext V t
              rfl
            exact hγ_incl.symm.trans
              ((congrArg (incl ≫ ·)
                  (toSheafify_sheafifyLift J γ Fbundle.X.property).symm).trans
                ((Category.assoc incl (toSheafify J pack.presheaf)
                    (sheafifyLift J γ Fbundle.X.property)).symm.trans
                  (congrArg (· ≫ sheafifyLift J γ Fbundle.X.property) hSf.symm)))
          comm₂₃ := by
            apply Sheaf.hom_ext
            change sheafifyLift J γ Fbundle.X.property ≫ Fbundle.g.hom = Scech.g.hom
            have hSg : Scech.g.hom = sheafifyMap J pack.degree := by
              dsimp [Scech, cechCocycleExtension, sheafifyMap]
            rw [hSg]
            exact (sheafifyLift_unique J (pack.degree ≫ toSheafify J Zpre) Z.property
              (sheafifyLift J γ Fbundle.X.property ≫ Fbundle.g.hom)
              ((Category.assoc (toSheafify J pack.presheaf)
                  (sheafifyLift J γ Fbundle.X.property) Fbundle.g.hom).trans
                ((congrArg (· ≫ Fbundle.g.hom)
                    (toSheafify_sheafifyLift J γ Fbundle.X.property)).trans hγ_deg))).trans
              (sheafifyLift_unique J (pack.degree ≫ toSheafify J Zpre) Z.property
                (sheafifyMap J pack.degree) (toSheafify_naturality _ pack.degree).symm).symm
        }, rfl, rfl⟩
      obtain ⟨φ, hφ₁, hφ₃⟩ := hmap
      have hse : Scech.ShortExact := cechCocycleExtension_shortExact Ostar U hU g hg
      have hnat := hse.extClass_naturality Fbundle.shortExact φ
      have hcech : TopCat.Sheaf.cechToH (X := TopCat.of X) (U := U) (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) Ostar (-g)
        (cechD_neg_eq_zero_of_pairs (Y := TopCat.of X) U _ g hg) =
          (cechCocycleExtension_shortExact Ostar U hU g hg).extClass :=
        cechCocycleClass_eq_extClass Ostar U hU g hg
      rw [hclass, hcech]
      have hnat' : (cechCocycleExtension_shortExact Ostar U hU g hg).extClass =
          Fbundle.shortExact.extClass := by
        rw [hφ₁, hφ₃] at hnat
        exact (Abelian.Ext.comp_mk₀_id
          (cechCocycleExtension_shortExact Ostar U hU g hg).extClass).symm.trans
          (hnat.trans (Abelian.Ext.mk₀_id_comp Fbundle.shortExact.extClass))
      exact hnat'.symm

/-- The scalar transition function between the preferred charts of a line bundle at `a` and `b`,
evaluating the `k`-linear coordinate change at `1`, extended by the identity outside the overlap. -/
def chartTransition (𝕜 : Type*) [NontriviallyNormedField 𝕜] (X : Type) [TopologicalSpace X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace 𝕜 E)]
    [FiberBundle 𝕜 E] [VectorBundle 𝕜 𝕜 E] (a b x : X) : 𝕜 :=
  (trivializationAt 𝕜 E a).coordChangeL 𝕜 (trivializationAt 𝕜 E b) x (1 : 𝕜)

section ChartCocycle

variable (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
  [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The chart frame at `a` is the chart transition times the chart frame at `b`. -/
theorem chartFrame_relation {a b x : X} (ha : x ∈ (trivializationAt ℂ E a).baseSet)
    (hb : x ∈ (trivializationAt ℂ E b).baseSet) :
    (trivializationAt ℂ E a).symm x (1 : ℂ) =
      chartTransition ℂ X E a b x • (trivializationAt ℂ E b).symm x (1 : ℂ) := by
  have hlin := map_smul ((trivializationAt ℂ E b).symmL ℂ x) (chartTransition ℂ X E a b x) (1 : ℂ)
  rw [Trivialization.symmL_apply _ hb, Trivialization.symmL_apply _ hb, smul_eq_mul, mul_one] at hlin
  rw [← hlin, chartTransition, Trivialization.coordChangeL_apply _ _ ⟨ha, hb⟩]
  exact ((trivializationAt ℂ E b).symm_apply_apply_mk hb _).symm

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The singleton-basis local frame in one preferred chart is the scalar transition times the
singleton-basis local frame in another preferred chart, over any nontrivially normed field. -/
theorem chartFrame_relation_local
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (Y : Type) [TopologicalSpace Y]
    (E' : Y → Type) [∀ y, AddCommGroup (E' y)] [∀ y, Module 𝕜 (E' y)]
    [∀ y, TopologicalSpace (E' y)] [TopologicalSpace (TotalSpace 𝕜 E')]
    [FiberBundle 𝕜 E'] [VectorBundle 𝕜 𝕜 E'] {a b x : Y}
    (ha : x ∈ (trivializationAt 𝕜 E' a).baseSet)
    (hb : x ∈ (trivializationAt 𝕜 E' b).baseSet) :
    (trivializationAt 𝕜 E' a).localFrame (Module.Basis.singleton Unit 𝕜) default x =
      chartTransition 𝕜 Y E' a b x •
        (trivializationAt 𝕜 E' b).localFrame (Module.Basis.singleton Unit 𝕜) default x := by
  have heq_a : (trivializationAt 𝕜 E' a).localFrame (Module.Basis.singleton Unit 𝕜) default x =
      (trivializationAt 𝕜 E' a).symm x (1 : 𝕜) := by
    rw [(trivializationAt 𝕜 E' a).localFrame_apply_of_mem_baseSet
      (Module.Basis.singleton Unit 𝕜) ha,
      TauCeti.Manifold.basisAt_apply (Module.Basis.singleton Unit 𝕜) ha default,
      Module.Basis.singleton_apply]
    exact (trivializationAt 𝕜 E' a).symmL_apply ha 1
  have heq_b : (trivializationAt 𝕜 E' b).localFrame (Module.Basis.singleton Unit 𝕜) default x =
      (trivializationAt 𝕜 E' b).symm x (1 : 𝕜) := by
    rw [(trivializationAt 𝕜 E' b).localFrame_apply_of_mem_baseSet
      (Module.Basis.singleton Unit 𝕜) hb,
      TauCeti.Manifold.basisAt_apply (Module.Basis.singleton Unit 𝕜) hb default,
      Module.Basis.singleton_apply]
    exact (trivializationAt 𝕜 E' b).symmL_apply hb 1
  rw [heq_a, heq_b]
  have hlin := map_smul ((trivializationAt 𝕜 E' b).symmL 𝕜 x)
    (chartTransition 𝕜 Y E' a b x) (1 : 𝕜)
  rw [Trivialization.symmL_apply _ hb, Trivialization.symmL_apply _ hb,
    smul_eq_mul, mul_one] at hlin
  rw [← hlin, chartTransition, Trivialization.coordChangeL_apply _ _ ⟨ha, hb⟩]
  exact ((trivializationAt 𝕜 E' b).symm_apply_apply_mk hb _).symm

/-- The scalar chart transitions multiply along three charts (general over any non-trivially normed field). -/
theorem chartTransition_mul (𝕜 : Type*) [NontriviallyNormedField 𝕜] (Y : Type) [TopologicalSpace Y]
    (E' : Y → Type) [∀ x, AddCommGroup (E' x)] [∀ x, Module 𝕜 (E' x)]
    [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace 𝕜 E')]
    [FiberBundle 𝕜 E'] [VectorBundle 𝕜 𝕜 E'] {a b c x : Y}
    (ha : x ∈ (trivializationAt 𝕜 E' a).baseSet) (hb : x ∈ (trivializationAt 𝕜 E' b).baseSet)
    (hc : x ∈ (trivializationAt 𝕜 E' c).baseSet) :
    chartTransition 𝕜 Y E' a b x * chartTransition 𝕜 Y E' b c x = chartTransition 𝕜 Y E' a c x := by
  have hv : (trivializationAt 𝕜 E' b).symm x (chartTransition 𝕜 Y E' a b x) =
      (trivializationAt 𝕜 E' a).symm x (1 : 𝕜) := by
    rw [chartTransition, Trivialization.coordChangeL_apply _ _ ⟨ha, hb⟩]
    exact (trivializationAt 𝕜 E' b).symm_apply_apply_mk hb _
  have hs := map_smul ((trivializationAt 𝕜 E' b).coordChangeL 𝕜 (trivializationAt 𝕜 E' c) x)
    (chartTransition 𝕜 Y E' a b x) (1 : 𝕜)
  simp only [smul_eq_mul, mul_one] at hs
  calc chartTransition 𝕜 Y E' a b x * chartTransition 𝕜 Y E' b c x
      = (trivializationAt 𝕜 E' b).coordChangeL 𝕜 (trivializationAt 𝕜 E' c) x
          (chartTransition 𝕜 Y E' a b x) := hs.symm
    _ = chartTransition 𝕜 Y E' a c x := by
      rw [Trivialization.coordChangeL_apply _ _ ⟨hb, hc⟩, hv, chartTransition,
        Trivialization.coordChangeL_apply _ _ ⟨ha, hc⟩]

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The chart transition from a chart to itself is one. -/
theorem chartTransition_self {a x : X} (ha : x ∈ (trivializationAt ℂ E a).baseSet) :
    chartTransition ℂ X E a a x = 1 := by
  rw [chartTransition, Trivialization.coordChangeL_apply _ _ ⟨ha, ha⟩]
  exact congrArg Prod.snd ((trivializationAt ℂ E a).apply_mk_symm ha (1 : ℂ))

variable [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

/-- The chart transition is holomorphic on any open set inside both chart domains (general over any complex normed model). -/
theorem chartTransition_contMDiff {E₀ H : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
    [TopologicalSpace H] (I : ModelWithCorners ℂ E₀ H) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I ω Y] (B : Y → Type) [∀ x, AddCommGroup (B x)]
    [∀ x, Module ℂ (B x)] [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace ℂ B)]
    [FiberBundle ℂ B] [VectorBundle ℂ ℂ B] [ContMDiffVectorBundle ω ℂ B I]
    (W : Opens Y) {a b : Y} (hW : (W : Set Y) ⊆ (trivializationAt ℂ B a).baseSet ∩ (trivializationAt ℂ B b).baseSet) :
    ContMDiff I 𝓘(ℂ) ω (fun x : W => chartTransition ℂ Y B a b x.1) := by
  have h := contMDiffOn_coordChangeL (IB := I) (n := ω)
    (trivializationAt ℂ B a) (trivializationAt ℂ B b)
  have h' := h.clm_apply (contMDiffOn_const (c := (1 : ℂ)))
  intro x
  exact ((h' x.1 (hW x.2)).contMDiffAt ((((trivializationAt ℂ B a).open_baseSet.inter
    (trivializationAt ℂ B b).open_baseSet).mem_nhds (hW x.2)))).comp x
      contMDiff_subtypeVal.contMDiffAt

omit [T2Space X] [SecondCountableTopology X] in
/-- The holomorphic local frame obtained by restricting the singleton local frame of the trivialization at `b` to `W`. -/
def chartFrame (b : X) (W : Opens X) (hW : (W : Set X) ⊆ (trivializationAt ℂ E b).baseSet) :
    LocalFrame d X E W :=
  LocalFrame.mk (fun x => (trivializationAt ℂ E b).localFrame (Module.Basis.singleton Unit ℂ) default x.1) (
    LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) (E := E)
      (fun x : W => (trivializationAt ℂ E b).localFrame (Module.Basis.singleton Unit ℂ) default x.1) (by
    intro x h0
    have hx := hW x.2
    have heq : (trivializationAt ℂ E b).localFrame (Module.Basis.singleton Unit ℂ) default x.1 =
        (trivializationAt ℂ E b).symm x.1 (1 : ℂ) := by
      rw [(trivializationAt ℂ E b).localFrame_apply_of_mem_baseSet (Module.Basis.singleton Unit ℂ) hx,
        TauCeti.Manifold.basisAt_apply (Module.Basis.singleton Unit ℂ) hx default, Module.Basis.singleton_apply]
      exact (trivializationAt ℂ E b).symmL_apply hx 1
    have h0' : (trivializationAt ℂ E b).symm x.1 (1 : ℂ) = 0 := by
      have h := h0
      simp only [heq] at h
      exact h
    have h1 := (trivializationAt ℂ E b).apply_mk_symm hx (1 : ℂ)
    rw [h0'] at h1
    have h2 := congrArg Prod.snd h1
    have h3 : ((trivializationAt ℂ E b) ⟨x.1, (0 : E x.1)⟩).2 = 0 :=
      ((trivializationAt ℂ E b).linear ℂ hx).map_zero
    exact zero_ne_one (h3.symm.trans h2)) (by
    intro x
    have hx := hW x.2
    have htar : ((x.1, (1 : ℂ)) : X × ℂ) ∈ (trivializationAt ℂ E b).target :=
      (trivializationAt ℂ E b).mem_target.2 hx
    have hsymm := (trivializationAt ℂ E b).contMDiffOn_symm (IB := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
    have hat := (hsymm _ htar).contMDiffAt ((trivializationAt ℂ E b).open_target.mem_nhds htar)
    have hf : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun y : W => ((y.1, (1 : ℂ)) : X × ℂ)) x :=
      contMDiff_subtypeVal.contMDiffAt.prodMk contMDiffAt_const
    have h_at : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun y : W => (⟨y.1, (trivializationAt ℂ E b).symm y.1 (1 : ℂ)⟩ : TotalSpace ℂ E)) x :=
      (hat.comp x hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
        (trivializationAt ℂ E b).mk_symm (hW y.2) (1 : ℂ))
    exact h_at.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      have hy := hW y.2
      have heq_y : (trivializationAt ℂ E b).localFrame (Module.Basis.singleton Unit ℂ) default y.1 =
          (trivializationAt ℂ E b).symm y.1 (1 : ℂ) := by
        rw [(trivializationAt ℂ E b).localFrame_apply_of_mem_baseSet (Module.Basis.singleton Unit ℂ) hy,
          TauCeti.Manifold.basisAt_apply (Module.Basis.singleton Unit ℂ) hy default, Module.Basis.singleton_apply]
        exact (trivializationAt ℂ E b).symmL_apply hy 1
      simp [heq_y])))

/-- The chart transition as a unit of holomorphic functions on a double overlap. -/
def chartTransitionUnit (W : X → Opens X)
    (hW : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ E b).baseSet) (a b : X) :
    ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op (W a ⊓ W b)))ˣ where
  val := TauCeti.holomorphicStructureSheaf.ofContMDiff (fun x => chartTransition ℂ X E a b x.1)
    (chartTransition_contMDiff (I := 𝓘(ℂ, Fin d → ℂ)) X E (W a ⊓ W b) (fun _ hx => ⟨hW a hx.1, hW b hx.2⟩))
  inv := TauCeti.holomorphicStructureSheaf.ofContMDiff (fun x => chartTransition ℂ X E b a x.1)
    (chartTransition_contMDiff (I := 𝓘(ℂ, Fin d → ℂ)) X E (W a ⊓ W b) (fun _ hx => ⟨hW b hx.2, hW a hx.1⟩))
  val_inv := by
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    rw [TauCeti.holomorphicStructureSheaf.mul_apply, TauCeti.holomorphicStructureSheaf.one_apply]
    erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
      TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    rw [chartTransition_mul ℂ X E (hW a x.2.1) (hW b x.2.2) (hW a x.2.1),
      chartTransition_self X E (hW a x.2.1)]
  inv_val := by
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    rw [TauCeti.holomorphicStructureSheaf.mul_apply, TauCeti.holomorphicStructureSheaf.one_apply]
    erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
      TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    rw [chartTransition_mul ℂ X E (hW b x.2.2) (hW a x.2.1) (hW b x.2.2),
      chartTransition_self X E (hW b x.2.2)]

omit [T2Space X] [SecondCountableTopology X] in
/-- Evaluating the chart transition unit gives the chart transition. -/
theorem chartTransitionUnit_apply (W : X → Opens X)
    (hW : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ E b).baseSet) (a b : X)
    (x : ↥(W a ⊓ W b)) :
    ((chartTransitionUnit d X E W hW a b :
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op (W a ⊓ W b)))ˣ) :
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op (W a ⊓ W b))) x =
      chartTransition ℂ X E a b x.1 :=
  TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ x

/-- The Cech one-cochain of chart transitions on a cover refining the chart domains. -/
def chartCochain (W : X → Opens X)
    (hW : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ E b).baseSet) :
    TopCat.Presheaf.CechCochain (X := TopCat.of X) W
      ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj 1 :=
  cechCochainOfPairs fun a b => Additive.ofMul (chartTransitionUnit d X E W hW a b)

omit [T2Space X] [SecondCountableTopology X] in
/-- On a double overlap the chart cochain is the chart transition. -/
theorem chartCochain_pair (W : X → Opens X)
    (hW : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ E b).baseSet) (a b : X) :
    cechPair (chartCochain d X E W hW) a b =
      Additive.ofMul (chartTransitionUnit d X E W hW a b) :=
  cechPair_cechCochainOfPairs (Y := TopCat.of X) (U := W)
    (P := ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj)
    (fun a b => Additive.ofMul (chartTransitionUnit d X E W hW a b)) a b

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Restricting a unit of holomorphic functions and evaluating is evaluating at the same point. -/
theorem holomorphicUnits_map_apply {A B : Opens X} (h : B ≤ A)
    (u : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op A))ˣ) (x : B) :
    ((Additive.toMul (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (homOfLE h).op
        (Additive.ofMul u)) :
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op B))ˣ) :
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op B)) x =
      (u : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op A)) ⟨x.1, h x.2⟩ := by
  change ((Units.map ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.map
      (homOfLE h).op).hom.toMonoidHom u :
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op B))ˣ) :
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op B)) x = _
  exact TauCeti.holomorphicStructureSheaf.map_apply (homOfLE h).op
    (u : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op A)) x

omit [T2Space X] [SecondCountableTopology X] in
/-- The chart cochain satisfies the cocycle identity on triple overlaps. -/
theorem chartCochain_cocycle (W : X → Opens X)
    (hW : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ E b).baseSet) (i j k : X) :
    ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (CategoryTheory.homOfLE
        (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W j from inf_le_left)).op (cechPair (chartCochain d X E W hW) i j) +
      ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (CategoryTheory.homOfLE
        (show W i ⊓ W j ⊓ W k ≤ W j ⊓ W k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair (chartCochain d X E W hW) j k) =
    ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (CategoryTheory.homOfLE
        (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair (chartCochain d X E W hW) i k) := by
  rw [chartCochain_pair, chartCochain_pair, chartCochain_pair]
  refine Additive.toMul.injective (Units.ext (TauCeti.holomorphicStructureSheaf.ext fun x => ?_))
  let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X
  let P := ((CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of X))).obj O).obj
  let A : (O.obj.obj (op (W i ⊓ W j ⊓ W k)))ˣ := Additive.toMul (P.map (homOfLE
    (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W j from inf_le_left)).op
      (Additive.ofMul (chartTransitionUnit d X E W hW i j)))
  let B : (O.obj.obj (op (W i ⊓ W j ⊓ W k)))ˣ := Additive.toMul (P.map (homOfLE
    (show W i ⊓ W j ⊓ W k ≤ W j ⊓ W k from
      le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op
      (Additive.ofMul (chartTransitionUnit d X E W hW j k)))
  let C : (O.obj.obj (op (W i ⊓ W j ⊓ W k)))ˣ := Additive.toMul (P.map (homOfLE
    (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W k from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op
      (Additive.ofMul (chartTransitionUnit d X E W hW i k)))
  have hA : (A : O.obj.obj (op (W i ⊓ W j ⊓ W k))) x = chartTransition ℂ X E i j x.1 :=
    (holomorphicUnits_map_apply d X _ _ x).trans (chartTransitionUnit_apply d X E W hW i j _)
  have hB : (B : O.obj.obj (op (W i ⊓ W j ⊓ W k))) x = chartTransition ℂ X E j k x.1 :=
    (holomorphicUnits_map_apply d X _ _ x).trans (chartTransitionUnit_apply d X E W hW j k _)
  have hC : (C : O.obj.obj (op (W i ⊓ W j ⊓ W k))) x = chartTransition ℂ X E i k x.1 :=
    (holomorphicUnits_map_apply d X _ _ x).trans (chartTransitionUnit_apply d X E W hW i k _)
  change ((A * B : (O.obj.obj (op (W i ⊓ W j ⊓ W k)))ˣ) :
    O.obj.obj (op (W i ⊓ W j ⊓ W k))) x = (C : O.obj.obj (op (W i ⊓ W j ⊓ W k))) x
  rw [Units.val_mul, TauCeti.holomorphicStructureSheaf.mul_apply, hA, hB, hC]
  exact chartTransition_mul ℂ X E (hW i x.2.1.1) (hW j x.2.1.2) (hW k x.2.2)

/-- If frames `t_b` of a line bundle `F` over a cover change by the chart transitions of `E`, then
`F` has the Cech class of the inverse chart cocycle of `E`. -/
theorem lineBundleClass_eq_of_chartRelation
    (F : X → Type) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, TopologicalSpace (F x)] [TopologicalSpace (TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [ContMDiffVectorBundle ω ℂ F 𝓘(ℂ, Fin d → ℂ)]
    (W : X → Opens X) (hW : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ E b).baseSet)
    (hcover : ∀ x : X, ∃ i, x ∈ W i) (t : ∀ b, LocalFrame d X F (W b))
    (ht : ∀ a b (x : ↥(W a ⊓ W b)),
      (t a).toSection ⟨x.1, (inf_le_left : W a ⊓ W b ≤ W a) x.2⟩ =
        chartTransition ℂ X E a b x.1 • (t b).toSection ⟨x.1, (inf_le_right : W a ⊓ W b ≤ W b) x.2⟩) :
    lineBundleClass d X F =
      TopCat.Sheaf.cechToH (X := TopCat.of X) (U := W)
        (top_unique fun x _ => Opens.mem_iSup.mpr (hcover x))
        ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)) (-chartCochain d X E W hW)
        (cechD_neg_eq_zero_of_pairs (Y := TopCat.of X) W _ (chartCochain d X E W hW)
          (chartCochain_cocycle d X E W hW)) :=
  lineBundleClass_eq_cechToH d X F W hcover t (chartCochain d X E W hW)
    (fun a b x => by
      rw [chartCochain_pair]
      refine (ht a b x).trans ?_
      rw [← chartTransitionUnit_apply d X E W hW a b x]
      rfl)
    (chartCochain_cocycle d X E W hW)

/-- If the chart transitions of `C` are the products of those of `A` and `B`, then the class of `C`
is the sum of the classes of `A` and `B`. -/
theorem lineBundleClass_add_of_chartTransition
    (A : X → Type) [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, TopologicalSpace (A x)] [TopologicalSpace (TotalSpace ℂ A)]
    [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [ContMDiffVectorBundle ω ℂ A 𝓘(ℂ, Fin d → ℂ)]
    (B : X → Type) [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace ℂ B)]
    [FiberBundle ℂ B] [VectorBundle ℂ ℂ B] [ContMDiffVectorBundle ω ℂ B 𝓘(ℂ, Fin d → ℂ)]
    (C : X → Type) [∀ x, AddCommGroup (C x)] [∀ x, Module ℂ (C x)]
    [∀ x, TopologicalSpace (C x)] [TopologicalSpace (TotalSpace ℂ C)]
    [FiberBundle ℂ C] [VectorBundle ℂ ℂ C] [ContMDiffVectorBundle ω ℂ C 𝓘(ℂ, Fin d → ℂ)]
    (h : ∀ a b x, x ∈ (trivializationAt ℂ A a).baseSet → x ∈ (trivializationAt ℂ B a).baseSet →
      x ∈ (trivializationAt ℂ C a).baseSet → x ∈ (trivializationAt ℂ A b).baseSet →
      x ∈ (trivializationAt ℂ B b).baseSet → x ∈ (trivializationAt ℂ C b).baseSet →
      chartTransition ℂ X C a b x = chartTransition ℂ X A a b x * chartTransition ℂ X B a b x) :
    lineBundleClass d X C = lineBundleClass d X A + lineBundleClass d X B := by
  let W : X → Opens X := fun b =>
    ⟨(trivializationAt ℂ A b).baseSet ∩ (trivializationAt ℂ B b).baseSet ∩
        (trivializationAt ℂ C b).baseSet,
      ((trivializationAt ℂ A b).open_baseSet.inter (trivializationAt ℂ B b).open_baseSet).inter
        (trivializationAt ℂ C b).open_baseSet⟩
  have hA : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ A b).baseSet := fun _ _ hx => hx.1.1
  have hB : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ B b).baseSet := fun _ _ hx => hx.1.2
  have hC : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ C b).baseSet := fun _ _ hx => hx.2
  have hcover : ∀ x : X, ∃ i, x ∈ W i := fun x =>
    ⟨x, ⟨⟨mem_baseSet_trivializationAt ℂ A x, mem_baseSet_trivializationAt ℂ B x⟩,
      mem_baseSet_trivializationAt ℂ C x⟩⟩
  have hclassA := lineBundleClass_eq_of_chartRelation d X A A W hA hcover
    (fun b => chartFrame d X A b (W b) (hA b))
    (fun a b x => chartFrame_relation_local ℂ X A (hA a x.2.1) (hA b x.2.2))
  have hclassB := lineBundleClass_eq_of_chartRelation d X B B W hB hcover
    (fun b => chartFrame d X B b (W b) (hB b))
    (fun a b x => chartFrame_relation_local ℂ X B (hB a x.2.1) (hB b x.2.2))
  have hclassC := lineBundleClass_eq_of_chartRelation d X C C W hC hcover
    (fun b => chartFrame d X C b (W b) (hC b))
    (fun a b x => chartFrame_relation_local ℂ X C (hC a x.2.1) (hC b x.2.2))
  have hu : ∀ a b, chartTransitionUnit d X C W hC a b =
      chartTransitionUnit d X A W hA a b * chartTransitionUnit d X B W hB a b := fun a b =>
    Units.ext (TauCeti.holomorphicStructureSheaf.ext fun x => by
      rw [Units.val_mul, TauCeti.holomorphicStructureSheaf.mul_apply,
        chartTransitionUnit_apply, chartTransitionUnit_apply, chartTransitionUnit_apply]
      exact h a b x.1 (hA a x.2.1) (hB a x.2.1) (hC a x.2.1) (hA b x.2.2) (hB b x.2.2)
        (hC b x.2.2))
  have hcoch : chartCochain d X C W hC = chartCochain d X A W hA + chartCochain d X B W hB := by
    funext σ
    let P := ((CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of X))).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj
    let f := (homOfLE (show TopCat.Presheaf.cechOpen (X := TopCat.of X) W σ ≤ W (σ 0) ⊓ W (σ 1) from
      le_inf (iInf_le _ 0) (iInf_le _ 1))).op
    change P.map f (Additive.ofMul (chartTransitionUnit d X C W hC (σ 0) (σ 1))) =
      P.map f (Additive.ofMul (chartTransitionUnit d X A W hA (σ 0) (σ 1))) +
        P.map f (Additive.ofMul (chartTransitionUnit d X B W hB (σ 0) (σ 1)))
    rw [hu]
    let u : P.obj (op (W (σ 0) ⊓ W (σ 1))) :=
      Additive.ofMul (chartTransitionUnit d X A W hA (σ 0) (σ 1))
    let v : P.obj (op (W (σ 0) ⊓ W (σ 1))) :=
      Additive.ofMul (chartTransitionUnit d X B W hB (σ 0) (σ 1))
    exact map_add (P.map f).hom u v
  rw [hclassC, hclassA, hclassB, ← TopCat.Sheaf.cechToH_add]
  exact TopCat.Sheaf.cechToH_congr _ _ (by rw [hcoch, neg_add]) _ _

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The chart transitions of the trivial line bundle are one. -/
theorem chartTransition_trivial (a b x : X) : chartTransition ℂ X (Bundle.Trivial X ℂ) a b x = 1 :=
  chartTransition_self X (Bundle.Trivial X ℂ) (a := a) (Set.mem_univ x)

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The finite-rank core of a line bundle sends the constant vector `1` to the chart transition. -/
theorem lineBundleFiniteRankCore_coordChange_one {a b x : X}
    (ha : x ∈ (trivializationAt ℂ E a).baseSet) (hb : x ∈ (trivializationAt ℂ E b).baseSet) :
    (lineBundleFiniteRankCore ℂ E).core.coordChange a b x (fun _ => 1) =
      fun _ => chartTransition ℂ X E a b x := by
  rw [lineBundleFiniteRankCore_coordChange ℂ E a b x ⟨ha, hb⟩]
  funext i
  have h := VectorBundleCore.coordChange_congrModel_apply (TauCeti.pointIndexedCore ℂ ℂ E)
    (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)).symm a b x (fun _ => 1)
  exact (congrFun h i).trans (by
    simp [ContinuousLinearEquiv.piUnique_apply, ContinuousLinearEquiv.piUnique_symm_apply,
      TauCeti.pointIndexedCore_coordChange]
    exact uniqueElim_const _ i)

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The chart transition of a point-indexed scalar core is its coordinate change at `1`. -/
theorem chartTransition_coreFiber (Z : VectorBundleCore ℂ X ℂ X) (hindex : ∀ b, Z.indexAt b = b)
    {a b x : X} (ha : x ∈ (trivializationAt ℂ Z.Fiber a).baseSet)
    (hb : x ∈ (trivializationAt ℂ Z.Fiber b).baseSet) :
    chartTransition ℂ X Z.Fiber a b x = Z.coordChange a b x 1 := by
  have h := Z.trivializationAt_coordChangeL (⟨ha, hb⟩ :
    x ∈ (trivializationAt ℂ Z.Fiber a).baseSet ∩ (trivializationAt ℂ Z.Fiber b).baseSet)
  rw [hindex, hindex] at h
  exact DFunLike.congr_fun h (1 : ℂ)

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The product-transition core has scalar transition the product of the two transitions. -/
theorem tensorCore_coordChange_one
    (M : X → Type) [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)]
    [∀ x, TopologicalSpace (M x)] [TopologicalSpace (TotalSpace ℂ M)]
    [FiberBundle ℂ M] [VectorBundle ℂ ℂ M] {a b x : X}
    (hEa : x ∈ (trivializationAt ℂ E a).baseSet) (hEb : x ∈ (trivializationAt ℂ E b).baseSet)
    (hMa : x ∈ (trivializationAt ℂ M a).baseSet) (hMb : x ∈ (trivializationAt ℂ M b).baseSet) :
    ((tensor (lineBundleFiniteRankCore ℂ E) (lineBundleFiniteRankCore ℂ M)).core.congrModel
      (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))).coordChange a b x 1 =
      chartTransition ℂ X E a b x * chartTransition ℂ X M a b x := by
  let f := (lineBundleFiniteRankCore ℂ E).core.coordChange a b x
  let g := (lineBundleFiniteRankCore ℂ M).core.coordChange a b x
  have hk := congrFun (ContinuousLinearMap.kronecker_apply_mul f g
    (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))) (⟨0, Nat.one_pos⟩ : Fin (1 * 1))
  rw [show f (fun _ => 1) = _ from lineBundleFiniteRankCore_coordChange_one X E hEa hEb,
    show g (fun _ => 1) = _ from lineBundleFiniteRankCore_coordChange_one X M hMa hMb] at hk
  simp only [mul_one] at hk
  have h := VectorBundleCore.coordChange_congrModel_apply
    ((tensor (lineBundleFiniteRankCore ℂ E) (lineBundleFiniteRankCore ℂ M)).core)
    (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)) a b x 1
  have hmid : ⇑(ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
        ((f.kronecker g) (fun _ : Fin 1 => (1 : ℂ)))
      = chartTransition ℂ X E a b x * chartTransition ℂ X M a b x :=
    (congrFun (ContinuousLinearEquiv.piUnique_apply ℂ (fun _ : Fin 1 => ℂ)) _).trans hk
  have hsymm : (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)).symm (1 : ℂ)
      = fun _ : Fin 1 => (1 : ℂ) :=
    funext fun i =>
      (congrFun (congrFun (ContinuousLinearEquiv.piUnique_symm_apply ℂ (fun _ : Fin 1 => ℂ)) (1 : ℂ)) i).trans
        (uniqueElim_const (1 : ℂ) i)
  exact h.trans (by
    rw [TauCeti.FiniteRankBundleCore.coordChange_tensor]
    exact (congrArg (fun v => ⇑(ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)) ((f.kronecker g) v)) hsymm).trans hmid)

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The inverse-transition core has scalar transition the reversed transition. -/
theorem dualCore_coordChange_one {a b x : X}
    (ha : x ∈ (trivializationAt ℂ E a).baseSet) (hb : x ∈ (trivializationAt ℂ E b).baseSet) :
    ((dual (lineBundleFiniteRankCore ℂ E)).core.congrModel
      (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))).coordChange a b x 1 =
      chartTransition ℂ X E b a x := by
  let T : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) := (lineBundleFiniteRankCore ℂ E).core.coordChange b a x
  have h := VectorBundleCore.coordChange_congrModel_apply
    ((dual (lineBundleFiniteRankCore ℂ E)).core)
    (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)) a b x 1
  have hmid : ⇑(ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
        (T.piTranspose (fun _ : Fin 1 => (1 : ℂ)))
      = chartTransition ℂ X E b a x := by
    simp only [ContinuousLinearEquiv.piUnique_apply]
    have hsingle : (Pi.single default 1 : Fin 1 → ℂ) = fun _ => 1 := by
      funext i
      fin_cases i
      simp
    have hT : T (fun _ => 1) = _ := lineBundleFiniteRankCore_coordChange_one X E hb ha
    rw [ContinuousLinearMap.piTranspose_apply, Fin.sum_univ_one, hsingle, hT]
    simp
  have hsymm : (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)).symm (1 : ℂ)
      = fun _ : Fin 1 => (1 : ℂ) :=
    funext fun i =>
      (congrFun (congrFun (ContinuousLinearEquiv.piUnique_symm_apply ℂ (fun _ : Fin 1 => ℂ)) (1 : ℂ)) i).trans
        (uniqueElim_const (1 : ℂ) i)
  rw [h, TauCeti.FiniteRankBundleCore.coordChange_dual]
  exact (congrArg (fun v => ⇑(ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)) (T.piTranspose v)) hsymm).trans hmid

end ChartCocycle

/-- Tensor additivity for the actual product-transition bundle `L ⊗ M`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.tensor_additivity"]
theorem tensor_additivity
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
    (M : X → Type) [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)]
    [∀ x, TopologicalSpace (M x)] [TopologicalSpace (TotalSpace ℂ M)]
    [FiberBundle ℂ M] [VectorBundle ℂ ℂ M]
    [ContMDiffVectorBundle ω ℂ M 𝓘(ℂ, Fin d → ℂ)] :
    let Z := (tensor (lineBundleFiniteRankCore ℂ L) (lineBundleFiniteRankCore ℂ M)).core.congrModel
      (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
    letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := tensorLineBundleCore_isHolomorphic d X L M
    lineBundleClass d X Z.Fiber = lineBundleClass d X L + lineBundleClass d X M := by
  intro Z
  letI hZ : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := tensorLineBundleCore_isHolomorphic d X L M
  have hZindex : ∀ b : X, Z.indexAt b = b := fun b =>
    (VectorBundleCore.indexAt_congrModel
        ((tensor (lineBundleFiniteRankCore ℂ L) (lineBundleFiniteRankCore ℂ M)).core)
        (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)) b).trans
      (TauCeti.FiniteRankBundleCore.indexAt_eq _ b)
  refine lineBundleClass_add_of_chartTransition d X L M Z.Fiber ?_
  intro a b x hLa hMa hZa hLb hMb hZb
  rw [chartTransition_coreFiber X Z hZindex hZa hZb]
  exact tensorCore_coordChange_one X L M hLa hLb hMa hMb

/-- The trivial holomorphic line bundle has vanishing transition class. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.unit_zero"]
theorem unit_zero : lineBundleClass d X (Bundle.Trivial X ℂ) = 0 := by
  have := ‹T2Space X›
  have := ‹SecondCountableTopology X›
  have h := lineBundleClass_add_of_chartTransition d X (Bundle.Trivial X ℂ) (Bundle.Trivial X ℂ)
    (Bundle.Trivial X ℂ) (fun a b x _ _ _ _ _ _ => by
      rw [chartTransition_trivial, mul_one])
  exact left_eq_add.mp h

/-- The inverse-transition core is holomorphic. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.dual_bundle_holomorphic"]
theorem dualLineBundleCore_isHolomorphic
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    let Z := (dual (lineBundleFiniteRankCore ℂ L)).core
    (Z.congrModel (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))).IsContMDiff
      𝓘(ℂ, Fin d → ℂ) ω := by
  have := ‹T2Space X›
  have := ‹SecondCountableTopology X›
  have := ‹IsManifold 𝓘(ℂ, Fin d → ℂ) ω X›
  let _ : (lineBundleFiniteRankCore ℂ L).core.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    lineBundleFiniteRankCore_isHolomorphic d X L
  exact (dual (lineBundleFiniteRankCore ℂ L)).core.isContMDiff_changeModel _

/-- Dual negation: `τ_X` of the inverse-transition core (fibre-`ℂ` form of `L^∨`) is `-τ_X(L)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.dual_negation"]
theorem dual_negation
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    let Z := (dual (lineBundleFiniteRankCore ℂ L)).core.congrModel
      (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
    letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := dualLineBundleCore_isHolomorphic d X L
    lineBundleClass d X Z.Fiber = -lineBundleClass d X L := by
  intro Z
  letI hZ : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := dualLineBundleCore_isHolomorphic d X L
  have hZindex : ∀ b : X, Z.indexAt b = b := fun b =>
    (VectorBundleCore.indexAt_congrModel ((dual (lineBundleFiniteRankCore ℂ L)).core)
        (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)) b).trans
      (TauCeti.FiniteRankBundleCore.indexAt_eq _ b)
  have hadd := lineBundleClass_add_of_chartTransition d X Z.Fiber L (Bundle.Trivial X ℂ)
    (fun a b x hZa hLa _ hZb hLb _ => by
      rw [chartTransition_trivial, chartTransition_coreFiber X Z hZindex hZa hZb,
        dualCore_coordChange_one X L hLa hLb, chartTransition_mul ℂ X L hLb hLa hLb,
        chartTransition_self X L hLb])
  rw [unit_zero d X] at hadd
  exact eq_neg_of_add_eq_zero_left hadd.symm

/-- Mathlib's holomorphic Hom bundle `x ↦ (L x →L[ℂ] ℂ)` is holomorphically isomorphic to the
inverse-transition core. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.dual_hom_iso"]
theorem dual_hom_iso
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    let Z := (dual (lineBundleFiniteRankCore ℂ L)).core.congrModel
      (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
    ∃ φ : ∀ x, (L x →L[ℂ] Bundle.Trivial X ℂ x) ≃L[ℂ] Z.Fiber x,
      ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun p : TotalSpace (ℂ →L[ℂ] ℂ)
            (fun x : X => L x →L[ℂ] Bundle.Trivial X ℂ x) =>
          TotalSpace.mk' ℂ p.1 ((φ p.1).toContinuousLinearMap p.2)) := by
  have := ‹T2Space X›
  have := ‹SecondCountableTopology X›
  classical
  let Z := (dual (lineBundleFiniteRankCore ℂ L)).core.congrModel
    (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
  have hZhol : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    dualLineBundleCore_isHolomorphic d X L
  suffices hmap : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω →
      ∃ φ : ∀ x, (L x →L[ℂ] Bundle.Trivial X ℂ x) ≃L[ℂ] Z.Fiber x,
        ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ))
          (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
          (fun p : TotalSpace (ℂ →L[ℂ] ℂ)
              (fun x : X => L x →L[ℂ] Bundle.Trivial X ℂ x) =>
            TotalSpace.mk' ℂ p.1 ((φ p.1).toContinuousLinearMap p.2))
    from hmap hZhol
  intro _hZ
  let e (x : X) : L x ≃L[ℂ] ℂ := VectorBundle.continuousLinearEquivAt ℂ ℂ L x
  let φ (x : X) : (L x →L[ℂ] Bundle.Trivial X ℂ x) ≃L[ℂ] Z.Fiber x :=
    ((e x).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)).trans
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).symm
  have hcoord (i x : X) (hx : x ∈ (trivializationAt ℂ L i).baseSet)
      (f : L x →L[ℂ] Bundle.Trivial X ℂ x) :
      Z.coordChange x i x (φ x f) =
        (ContinuousLinearMap.inCoordinates ℂ L ℂ (Bundle.Trivial X ℂ) i x i x f) 1 := by
    let ex := e x
    let ei := (trivializationAt ℂ L i).continuousLinearEquivAt ℂ x hx
    let c := (trivializationAt ℂ L x).coordChangeL ℂ (trivializationAt ℂ L i) x
    have hc : c.symm = ei.symm.trans ex := by
      dsimp [c, ei, ex, e, VectorBundle.continuousLinearEquivAt]
      rw [Trivialization.symm_coordChangeL _ _
        ⟨hx, mem_baseSet_trivializationAt ℂ L x⟩]
      exact (Trivialization.comp_continuousLinearEquivAt_eq_coord_change
        (trivializationAt ℂ L i) (trivializationAt ℂ L x)
        ⟨hx, mem_baseSet_trivializationAt ℂ L x⟩).symm
    have hframe : ex.symm (c.symm 1) = ei.symm 1 := by
      rw [hc]
      simp
    have hscalar (a : ℂ) : ex.symm a = a • ex.symm 1 := by
      simpa only [smul_eq_mul, mul_one] using (map_smul ex.symm a (1 : ℂ))
    have hscalar' (a : ℂ) : c.symm a = a • c.symm 1 := by
      simpa only [smul_eq_mul, mul_one] using (map_smul c.symm a (1 : ℂ))
    have hlocal :
        (ContinuousLinearMap.inCoordinates ℂ L ℂ (Bundle.Trivial X ℂ) i x i x f) 1 =
          f (ei.symm 1) := by
      rw [ContinuousLinearMap.inCoordinates_eq hx (by simp)]
      have hei : (trivializationAt ℂ L i).symm x 1 = ei.symm 1 := by
        calc
          (trivializationAt ℂ L i).symm x 1 =
              (trivializationAt ℂ L i).symmL ℂ x 1 :=
            (Trivialization.symmL_apply (trivializationAt ℂ L i) hx 1).symm
          _ = ei.symm 1 :=
            (congrFun
              (Trivialization.symm_continuousLinearEquivAt_eq
                (trivializationAt ℂ L i) hx) 1).symm
      exact congrArg f hei
    have htransition (z : ℂ) : Z.coordChange x i x z = c.symm z := by
      let T : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
        (lineBundleFiniteRankCore ℂ L).core.coordChange i x x
      have hmid : ⇑(ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
          (T.piTranspose (fun _ : Fin 1 => z)) = c.symm z := by
        simp only [ContinuousLinearEquiv.piUnique_apply]
        rw [ContinuousLinearMap.piTranspose_apply, Fin.sum_univ_one]
        have hrev := Trivialization.symm_coordChangeL (R := ℂ) (trivializationAt ℂ L x)
          (trivializationAt ℂ L i) ⟨hx, mem_baseSet_trivializationAt ℂ L x⟩
        have hT : T (Pi.single default 1) 0 = c.symm 1 := by
          let E := ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)
          dsimp only [T]
          rw [lineBundleFiniteRankCore_coordChange ℂ L i x x
            ⟨hx, mem_baseSet_trivializationAt ℂ L x⟩]
          have happ := VectorBundleCore.coordChange_congrModel_apply (TauCeti.pointIndexedCore ℂ ℂ L)
            (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)).symm i x x (Pi.single default 1)
          exact (congrFun happ 0).trans (by
            rw [TauCeti.pointIndexedCore_coordChange, ← hrev]
            simp [E, c, ContinuousLinearEquiv.piUnique_apply, ContinuousLinearEquiv.piUnique_symm_apply])
        rw [hT]
        rw [hscalar' z, smul_eq_mul, mul_comm]
      have h := VectorBundleCore.coordChange_congrModel_apply
        ((dual (lineBundleFiniteRankCore ℂ L)).core)
        (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)) x i x z
      have hsymm : (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)).symm z
          = fun _ : Fin 1 => z :=
        funext fun k =>
          (congrFun (congrFun (ContinuousLinearEquiv.piUnique_symm_apply ℂ (fun _ : Fin 1 => ℂ)) z) k).trans
            (uniqueElim_const z k)
      exact h.trans (by
        rw [TauCeti.FiniteRankBundleCore.coordChange_dual]
        exact (congrArg (fun v => ⇑(ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)) (T.piTranspose v)) hsymm).trans hmid)
    change Z.coordChange x i x (f (ex.symm 1)) = _
    rw [htransition]
    rw [hscalar' (f (ex.symm 1)), hlocal, ← hframe, hscalar (c.symm 1), map_smul]
    change f (ex.symm 1) * c.symm 1 = c.symm 1 * f (ex.symm 1)
    exact mul_comm _ _
  refine ⟨φ, ?_⟩
  intro p₀
  have hid : ContMDiffAt
      (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ))
      (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω id p₀ := contMDiffAt_id
  have hs := (Bundle.contMDiffAt_totalSpace.mp hid).2
  have heval := hs.clm_apply (contMDiffAt_const (c := (1 : ℂ)))
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨Bundle.contMDiffAt_proj _, ?_⟩
  apply heval.congr_of_eventuallyEq
  have hnhds : ∀ᶠ p in nhds p₀, p.1 ∈ (trivializationAt ℂ L p₀.1).baseSet :=
    (FiberBundle.continuous_proj (ℂ →L[ℂ] ℂ)
      (fun x : X => L x →L[ℂ] Bundle.Trivial X ℂ x)).continuousAt
      ((trivializationAt ℂ L p₀.1).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt ℂ L p₀.1))
  have hZindex : ∀ b : X, Z.indexAt b = b := fun b =>
    (VectorBundleCore.indexAt_congrModel ((dual (lineBundleFiniteRankCore ℂ L)).core)
        (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)) b).trans
      (TauCeti.FiniteRankBundleCore.indexAt_eq _ b)
  filter_upwards [hnhds] with p hp
  rw [hom_trivializationAt_apply, Z.trivializationAt, ← Z.localTrivAt_def,
    VectorBundleCore.localTriv_apply, hZindex, hZindex]
  exact hcoord p₀.1 p.1 hp p.2

/-- Holomorphic line-bundle isomorphisms preserve the actual transition class. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.isomorphism_invariance"]
theorem isomorphism_invariance
    (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
    (M : X → Type) [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)]
    [∀ x, TopologicalSpace (M x)] [TopologicalSpace (TotalSpace ℂ M)]
    [FiberBundle ℂ M] [VectorBundle ℂ ℂ M]
    [ContMDiffVectorBundle ω ℂ M 𝓘(ℂ, Fin d → ℂ)]
    (φ : ∀ x, L x ≃L[ℂ] M x)
    (hφ : ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ))
      (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun p : TotalSpace ℂ L => TotalSpace.mk' ℂ p.1 (φ p.1 p.2))) :
    lineBundleClass d X L = lineBundleClass d X M := by
  have := ‹T2Space X›
  have := ‹SecondCountableTopology X›
  let W : X → Opens X := fun b =>
    ⟨(trivializationAt ℂ L b).baseSet, (trivializationAt ℂ L b).open_baseSet⟩
  have hW : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ L b).baseSet := fun _ => subset_rfl
  have hcover : ∀ x : X, ∃ i, x ∈ W i := fun x => ⟨x, mem_baseSet_trivializationAt ℂ L x⟩
  let t : ∀ b, LocalFrame d X M (W b) := fun b =>
    LocalFrame.mk (fun x => φ x.1 ((chartFrame d X L b (W b) (hW b)).toSection x)) (
      LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) (E := M)
        (fun x : W b => φ x.1 ((chartFrame d X L b (W b) (hW b)).toSection x))
        (fun x h => (chartFrame d X L b (W b) (hW b)).ne_zero x ((φ x.1).map_eq_zero_iff.mp h))
        (hφ.comp (chartFrame d X L b (W b) (hW b)).contMDiff))
  have h₁ := lineBundleClass_eq_of_chartRelation d X L L W hW hcover
    (fun b => chartFrame d X L b (W b) (hW b))
    (fun a b x => chartFrame_relation_local ℂ X L (hW a x.2.1) (hW b x.2.2))
  have h₂ := lineBundleClass_eq_of_chartRelation d X L M W hW hcover t (fun a b x => by
    change φ x.1 ((trivializationAt ℂ L a).localFrame (Module.Basis.singleton Unit ℂ) default x.1) =
      chartTransition ℂ X L a b x.1 • φ x.1 ((trivializationAt ℂ L b).localFrame (Module.Basis.singleton Unit ℂ) default x.1)
    rw [chartFrame_relation_local ℂ X L (hW a x.2.1) (hW b x.2.2), map_smul])
  exact h₁.trans h₂.symm

/-- The four tensor laws for the actual transition-function class `lineBundleClass`,
for the product-transition tensor bundle, the trivial bundle, the inverse-transition dual
(identified with Mathlib's Hom bundle), and holomorphic isomorphisms; together with the
identification of `lineBundleClass` with the transition cocycle: for every open cover `U_i` of `X`
by holomorphic frames `s_i` of `L` with transition functions `g_ij ∈ O^*(U_i ∩ U_j)`
(`s_i = g_ij s_j` on `U_i ∩ U_j`), `lineBundleClass L` is the image of the inverse transition
cocycle under `TopCat.Sheaf.cechToH` in `H^1(X, O_X^*)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws"]
theorem transition_class_tensor_laws :
    (∀ (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
      [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
      [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
      [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
      (M : X → Type) [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)]
      [∀ x, TopologicalSpace (M x)] [TopologicalSpace (TotalSpace ℂ M)]
      [FiberBundle ℂ M] [VectorBundle ℂ ℂ M]
      [ContMDiffVectorBundle ω ℂ M 𝓘(ℂ, Fin d → ℂ)],
      let Z := (tensor (lineBundleFiniteRankCore ℂ L) (lineBundleFiniteRankCore ℂ M)).core.congrModel
        (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
      letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := tensorLineBundleCore_isHolomorphic d X L M
      lineBundleClass d X Z.Fiber = lineBundleClass d X L + lineBundleClass d X M) ∧
    lineBundleClass d X (Bundle.Trivial X ℂ) = 0 ∧
    (∀ (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
      [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
      [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
      [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)],
      let Z := (dual (lineBundleFiniteRankCore ℂ L)).core.congrModel
        (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
      letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := dualLineBundleCore_isHolomorphic d X L
      lineBundleClass d X Z.Fiber = -lineBundleClass d X L ∧
        ∃ φ : ∀ x, (L x →L[ℂ] Bundle.Trivial X ℂ x) ≃L[ℂ] Z.Fiber x,
          ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ))
            (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
            (fun p : TotalSpace (ℂ →L[ℂ] ℂ)
                (fun x : X => L x →L[ℂ] Bundle.Trivial X ℂ x) =>
              TotalSpace.mk' ℂ p.1 ((φ p.1).toContinuousLinearMap p.2))) ∧
    (∀ (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
      [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
      [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
      [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
      (M : X → Type) [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)]
      [∀ x, TopologicalSpace (M x)] [TopologicalSpace (TotalSpace ℂ M)]
      [FiberBundle ℂ M] [VectorBundle ℂ ℂ M]
      [ContMDiffVectorBundle ω ℂ M 𝓘(ℂ, Fin d → ℂ)]
      (φ : ∀ x, L x ≃L[ℂ] M x)
      (_hφ : ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ))
        (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun p : TotalSpace ℂ L => TotalSpace.mk' ℂ p.1 (φ p.1 p.2))),
      lineBundleClass d X L = lineBundleClass d X M) ∧
    (∀ (L : X → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
      [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
      [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
      [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
      {ι : Type} (U : ι → TopologicalSpace.Opens X) (hU : ∀ x : X, ∃ i, x ∈ U i)
      (s : ∀ i, LocalFrame d X L (U i))
      (g : TopCat.Presheaf.CechCochain (X := TopCat.of X) U
        ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj 1)
      (_hs : ∀ i j (x : ↥(U i ⊓ U j)),
        (s i).toSection ⟨x.1, (inf_le_left : U i ⊓ U j ≤ U i) x.2⟩ =
          (((Additive.toMul (cechPair g i j) :
              ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
                (Opposite.op (U i ⊓ U j)))ˣ) :
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
              (Opposite.op (U i ⊓ U j))) x) •
            (s j).toSection ⟨x.1, (inf_le_right : U i ⊓ U j ≤ U j) x.2⟩)
      (hg : ∀ i j k,
        ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (CategoryTheory.homOfLE
            (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op (cechPair g i j) +
          ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (CategoryTheory.homOfLE
            (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
              le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair g j k) =
        ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map (CategoryTheory.homOfLE
            (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
              le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair g i k)),
      lineBundleClass d X L =
        TopCat.Sheaf.cechToH (X := TopCat.of X) (U := U) (top_unique fun x _ => Opens.mem_iSup.mpr (hU x))
          ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)) (-g)
          (cechD_neg_eq_zero_of_pairs (Y := TopCat.of X) U _ g hg)) :=
  ⟨tensor_additivity d X, unit_zero d X,
    fun L => ⟨dual_negation d X L, dual_hom_iso d X L⟩,
    isomorphism_invariance d X, by
      intro L _ _ _ _ _ _ _ ι U hU s g hs hg
      exact lineBundleClass_eq_cechToH d X L U hU s g hs hg⟩

end
