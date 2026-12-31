module

public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
import all HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition_public.determinantLineBundleFrameMatrixExistenceUnique

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- Every finite locally free `O_Y`-module of constant rank `r` admits an atlas of frames whose
charts cover all points of the scheme `Y`, not only its `K`-points. -/
theorem exists_covering_topologicalVectorBundleOnPointsAtlas
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    (E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r) :
    ∃ a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj, ∀ x : Y.left, ∃ i, x ∈ a.X i := by
  classical
  have hframe : ∀ x : Y.left, ∃ V : Y.left.Opens, x ∈ V ∧
      Nonempty (SheafOfModules.free (R := Y.left.ringCatSheaf.over V)
        (ULift.{0} (Fin r)) ≅ E₀.obj.obj.over V) := by
    intro x
    obtain ⟨V, hx, σ, hσ, hfin⟩ :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_generatingSections E₀.obj x
    have hcard : Nat.card σ.I = r := by
      rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_natCard E₀.obj hx σ]
      exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.rank_apply E₀ x
    let eqv : ULift.{0} (Fin r) ≃ σ.I :=
      (Equiv.ulift.trans (finCongr hcard.symm)).trans (Finite.equivFin σ.I).symm
    exact ⟨V, hx, ⟨(SheafOfModules.freeFunctor.mapIso eqv.toIso) ≪≫ @asIso _ _ _ _ σ.π hσ⟩⟩
  exact
    ⟨{ I := Y.left
       X := fun x => (hframe x).choose
       indexAt := fun z => z.underlying
       mem_indexAt := fun z => (hframe z.underlying).choose_spec.1
       iso := fun i => (hframe i).choose_spec.2.some },
      fun x => ⟨x, (hframe x).choose_spec.1⟩⟩

/-- Every finite locally free `O_Y`-module of constant rank `r` admits an atlas of frames indexed
by the points of `Y`. -/
theorem exists_topologicalVectorBundleOnPointsAtlas
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    (E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r) :
    Nonempty (TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj) :=
  ⟨(exists_covering_topologicalVectorBundleOnPointsAtlas Y r E₀).choose⟩

/-- The base set of chart `i` in `topologicalVectorBundleOnPoints Y r E₀ a` is
`Point.overOpen (a.X i)`. -/
theorem topologicalVectorBundleOnPoints_baseSet
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    (E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj) (i : a.I) :
    (topologicalVectorBundleOnPoints Y r E₀ a).baseSet i = Point.overOpen (a.X i) := by
  rfl

/-- The preferred chart index of `z` in `topologicalVectorBundleOnPoints Y r E₀ a` is
`a.indexAt z`. -/
theorem topologicalVectorBundleOnPoints_indexAt
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    (E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj) (z : Point K Y) :
    (topologicalVectorBundleOnPoints Y r E₀ a).indexAt z = a.indexAt z := by
  rfl

/-- The coordinate change of `topologicalVectorBundleOnPoints Y r E₀ a` from chart `i` to chart
`j` at `z` is `Matrix.mulVecCLM` of the evaluation at `z` of the unique transition matrix `M`
satisfying the frame relation on `a.X i ⊓ a.X j`. -/
theorem topologicalVectorBundleOnPoints_coordChange_eq
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    (E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj)
    (i j : a.I) (z : Point K Y)
    (M : Matrix (Fin r) (Fin r) (Y.left.presheaf.obj (.op (a.X i ⊓ a.X j))))
    (hM :
      let E' : PresheafOfModulesOfCommRing.{0} Y.left.presheaf :=
        (Scheme.Modules.toPresheafOfModules Y.left).obj E₀.obj.obj
      let fv (s : a.I) (f : a.X i ⊓ a.X j ⟶ a.X s) (k : Fin r) :
          E'.obj (.op (a.X i ⊓ a.X j)) :=
        (a.iso s).hom.val.app (.op (Over.mk f))
          ((SheafOfModules.ιFree (R := Y.left.ringCatSheaf.over (a.X s)) (ULift.up k)).val.app
            (.op (Over.mk f))
            (1 : (Y.left.ringCatSheaf.over (a.X s)).obj.obj (.op (Over.mk f))))
      ∀ k : Fin r,
        fv i (infLELeft (a.X i) (a.X j)) k =
          ∑ l : Fin r, M l k • fv j (infLERight (a.X i) (a.X j)) l) :
    (topologicalVectorBundleOnPoints Y r E₀ a).coordChange i j z =
      (Matrix.of fun x y => Point.evaluate (a.X i ⊓ a.X j) (M x y) z).mulVecCLM := by
  have hdef : (topologicalVectorBundleOnPoints Y r E₀ a).coordChange i j z =
      (Matrix.of fun x y => Point.evaluate (a.X i ⊓ a.X j)
        ((determinantLineBundleFrameMatrixExistenceUnique Y.left r E₀.obj.obj a.I a.X a.iso
          i j (a.X i ⊓ a.X j) (infLELeft (a.X i) (a.X j)) (infLERight (a.X i) (a.X j))).choose
          x y) z).mulVecCLM := by
    rfl
  have hEq : M = (determinantLineBundleFrameMatrixExistenceUnique Y.left r E₀.obj.obj a.I a.X a.iso
      i j (a.X i ⊓ a.X j) (infLELeft (a.X i) (a.X j)) (infLERight (a.X i) (a.X j))).choose :=
    (determinantLineBundleFrameMatrixExistenceUnique Y.left r E₀.obj.obj a.I a.X a.iso
      i j (a.X i ⊓ a.X j) (infLELeft (a.X i) (a.X j)) (infLERight (a.X i) (a.X j))).choose_spec.2
      M hM
  rw [hdef, ← hEq]

/-- Any two atlases of frames for the same finite locally free `O_Y`-module of constant rank `r`
yield continuously isomorphic topological `K`-vector bundles on `Y(K)`. -/
theorem topologicalVectorBundleOnPoints_atlas_iso
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    (E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (a₁ a₂ : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj) :
    let _ : TopologicalSpace (Point K Y) := Point.analyticTopology
    ∃ φ : ∀ z : Point K Y,
      (topologicalVectorBundleOnPoints Y r E₀ a₁).Fiber z ≃L[K]
        (topologicalVectorBundleOnPoints Y r E₀ a₂).Fiber z,
      Continuous fun v : Bundle.TotalSpace (Fin r → K)
          (topologicalVectorBundleOnPoints Y r E₀ a₁).Fiber =>
        Bundle.TotalSpace.mk' (Fin r → K) v.proj (φ v.proj v.snd) := by
  classical
  let _ : TopologicalSpace (Point K Y) := Point.analyticTopology
  let Z₁ := topologicalVectorBundleOnPoints Y r E₀ a₁
  let Z₂ := topologicalVectorBundleOnPoints Y r E₀ a₂
  let E : Y.left.Modules := E₀.obj.obj
  let ι : Type := a₁.I ⊕ a₂.I
  let U : ι → Y.left.Opens := Sum.elim a₁.X a₂.X
  let e : ∀ s : ι, SheafOfModules.free (R := Y.left.ringCatSheaf.over (U s))
      (ULift.{0} (Fin r)) ≅ E.over (U s) := fun s =>
    match s with
    | .inl i => a₁.iso i
    | .inr j => a₂.iso j
  have hex := determinantLineBundleFrameMatrixExistenceUnique Y.left r E ι U e
  have hcoc := determinantLineBundleFrameMatrixCocycle Y.left r E ι U e
  have hid := determinantLineBundleFrameIdentityTransition Y.left r E ι U e
  have hres := determinantLineBundleFrameRestrictionCompatibility Y.left r E ι U e
  let G : ∀ s t : ι, Matrix (Fin r) (Fin r) (Y.left.presheaf.obj (.op (U s ⊓ U t))) := fun s t =>
    (hex s t (U s ⊓ U t) (infLELeft (U s) (U t)) (infLERight (U s) (U t))).choose
  have hG := fun s t =>
    (hex s t (U s ⊓ U t) (infLELeft (U s) (U t)) (infLERight (U s) (U t))).choose_spec
  have evalHom : ∀ (W : Y.left.Opens) (z : Point K Y), z.underlying ∈ W →
      ∃ ψ : Γ(Y.left, W) →+* K, ∀ s, Point.evaluate W s z = ψ s := fun W z hz =>
    ⟨z.stalkHom.hom.comp (Y.left.presheaf.germ W z.underlying hz).hom, fun s => by
      rw [Point.evaluate, dite_eq_left hz]; rfl⟩
  let mat : ι → ι → Point K Y → Matrix (Fin r) (Fin r) K := fun s t z a b =>
    Point.evaluate (U s ⊓ U t) (G s t a b) z
  have hself : ∀ s (z : Point K Y), z ∈ Point.overOpen (U s) → mat s s z = 1 := by
    intro s z hz
    have h1 : G s s = 1 := hid s (U s ⊓ U s) (infLELeft (U s) (U s)) (G s s) (hG s s).1.1
    have hz' : z.underlying ∈ U s ⊓ U s := ⟨hz, hz⟩
    obtain ⟨ψ, hψ⟩ := evalHom _ z hz'
    ext a b
    change Point.evaluate (U s ⊓ U s) (G s s a b) z = _
    rw [hψ, h1, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hcomp : ∀ s t u (z : Point K Y),
      z ∈ Point.overOpen (U s) → z ∈ Point.overOpen (U t) → z ∈ Point.overOpen (U u) →
      mat t u z * mat s t z = mat s u z := by
    intro s t u z hs ht hu
    let W : Y.left.Opens := (U s ⊓ U t) ⊓ U u
    have hzW : z.underlying ∈ W := ⟨⟨hs, ht⟩, hu⟩
    obtain ⟨ψ, hψ⟩ := evalHom W z hzW
    have hWst : W ≤ U s ⊓ U t := inf_le_left
    have hWtu : W ≤ U t ⊓ U u := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have hWsu : W ≤ U s ⊓ U u := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    let fs : W ⟶ U s := homOfLE (hWst.trans inf_le_left)
    let ft : W ⟶ U t := homOfLE (hWst.trans inf_le_right)
    let fu : W ⟶ U u := homOfLE inf_le_right
    obtain ⟨Hst, ⟨hHst, -⟩, -⟩ := hex s t W fs ft
    obtain ⟨Htu, ⟨hHtu, -⟩, -⟩ := hex t u W ft fu
    obtain ⟨Hsu, ⟨hHsu, -⟩, -⟩ := hex s u W fs fu
    have est := hres s t (U s ⊓ U t) W (homOfLE hWst) (infLELeft _ _) (infLERight _ _)
      (G s t) Hst (hG s t).1.1 hHst
    have etu := hres t u (U t ⊓ U u) W (homOfLE hWtu) (infLELeft _ _) (infLERight _ _)
      (G t u) Htu (hG t u).1.1 hHtu
    have esu := hres s u (U s ⊓ U u) W (homOfLE hWsu) (infLELeft _ _) (infLERight _ _)
      (G s u) Hsu (hG s u).1.1 hHsu
    have hc := (hcoc s t u W fs ft fu Hst Htu Hsu hHst hHtu hHsu).1
    have vst : ∀ a b, mat s t z a b = ψ (Hst a b) := fun a b => by
      change Point.evaluate _ _ z = _
      rw [Point.evaluate_res hWst _ z hzW, hψ, est]
    have vtu : ∀ a b, mat t u z a b = ψ (Htu a b) := fun a b => by
      change Point.evaluate _ _ z = _
      rw [Point.evaluate_res hWtu _ z hzW, hψ, etu]
    have vsu : ∀ a b, mat s u z a b = ψ (Hsu a b) := fun a b => by
      change Point.evaluate _ _ z = _
      rw [Point.evaluate_res hWsu _ z hzW, hψ, esu]
    ext a b
    rw [Matrix.mul_apply, vsu, hc, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [vtu, vst, map_mul]
  have hZ₁_coord : ∀ (i₁ i₂ : a₁.I) (z : Point K Y),
      Z₁.coordChange i₁ i₂ z = (mat (.inl i₁) (.inl i₂) z).mulVecCLM := fun i₁ i₂ z =>
    topologicalVectorBundleOnPoints_coordChange_eq Y r E₀ a₁ i₁ i₂ z
      (G (.inl i₁) (.inl i₂)) (hG (.inl i₁) (.inl i₂)).1.1
  have hZ₂_coord : ∀ (j₁ j₂ : a₂.I) (z : Point K Y),
      Z₂.coordChange j₁ j₂ z = (mat (.inr j₁) (.inr j₂) z).mulVecCLM := fun j₁ j₂ z =>
    topologicalVectorBundleOnPoints_coordChange_eq Y r E₀ a₂ j₁ j₂ z
      (G (.inr j₁) (.inr j₂)) (hG (.inr j₁) (.inr j₂)).1.1
  let φ0 : ∀ z : Point K Y, (Fin r → K) ≃L[K] (Fin r → K) := fun z =>
    ContinuousLinearEquiv.ofContinuousLinearMap
      ((mat (.inl (a₁.indexAt z)) (.inr (a₂.indexAt z)) z).mulVecCLM)
      ((mat (.inr (a₂.indexAt z)) (.inl (a₁.indexAt z)) z).mulVecCLM)
      (ContinuousLinearMap.ext fun v => by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          Matrix.mulVecCLM_apply, Matrix.mulVecCLM_apply, Matrix.mulVec_mulVec,
          hcomp (.inr (a₂.indexAt z)) (.inl (a₁.indexAt z)) (.inr (a₂.indexAt z)) z
            (a₂.mem_indexAt z) (a₁.mem_indexAt z) (a₂.mem_indexAt z),
          hself (.inr (a₂.indexAt z)) z (a₂.mem_indexAt z), Matrix.one_mulVec])
      (ContinuousLinearMap.ext fun v => by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          Matrix.mulVecCLM_apply, Matrix.mulVecCLM_apply, Matrix.mulVec_mulVec,
          hcomp (.inl (a₁.indexAt z)) (.inr (a₂.indexAt z)) (.inl (a₁.indexAt z)) z
            (a₁.mem_indexAt z) (a₂.mem_indexAt z) (a₁.mem_indexAt z),
          hself (.inl (a₁.indexAt z)) z (a₁.mem_indexAt z), Matrix.one_mulVec])
  let φ : ∀ z : Point K Y, Z₁.Fiber z ≃L[K] Z₂.Fiber z := φ0
  refine ⟨φ, ?_⟩
  rw [continuous_iff_continuousAt]
  intro v
  let i : a₁.I := a₁.indexAt v.proj
  let j : a₂.I := a₂.indexAt v.proj
  have hv₁ : v ∈ (Z₁.localTriv i).source := by
    rw [Z₁.mem_localTriv_source i v, topologicalVectorBundleOnPoints_baseSet]
    exact a₁.mem_indexAt v.proj
  have hv₂_base : v.proj ∈ (Z₂.localTriv j).baseSet := by
    rw [← VectorBundleCore.baseSet_at, topologicalVectorBundleOnPoints_baseSet]
    exact a₂.mem_indexAt v.proj
  refine (Z₂.localTriv j).continuousAt_of_comp_left
    (FiberBundle.continuous_proj (Fin r → K) Z₁.Fiber).continuousAt hv₂_base ?_
  have hfst : ContinuousAt (fun w : Bundle.TotalSpace (Fin r → K) Z₁.Fiber =>
      ((Z₂.localTriv j) (Bundle.TotalSpace.mk' (Fin r → K) w.proj (φ w.proj w.snd))).1) v :=
    (FiberBundle.continuous_proj (Fin r → K) Z₁.Fiber).continuousAt
  suffices hsnd : ContinuousAt (fun w : Bundle.TotalSpace (Fin r → K) Z₁.Fiber =>
      ((Z₂.localTriv j) (Bundle.TotalSpace.mk' (Fin r → K) w.proj (φ w.proj w.snd))).2) v from
    hfst.prodMk hsnd
  have hmat_cont : ContinuousOn (fun z : Point K Y => (mat (.inl i) (.inr j) z).mulVecCLM)
      (Point.overOpen (U (.inl i)) ∩ Point.overOpen (U (.inr j))) := by
    refine Matrix.continuousOn_mulVecCLM fun x y => ?_
    rw [continuousOn_iff']
    intro V hV
    refine ⟨Point.overOpen (U (.inl i) ⊓ U (.inr j)) ∩
      (fun z : Point K Y => Point.evaluate (U (.inl i) ⊓ U (.inr j)) (G (.inl i) (.inr j) x y) z)
        ⁻¹' V,
      Point.isOpen_overOpen_inter_preimage (U (.inl i) ⊓ U (.inr j)) (G (.inl i) (.inr j) x y) V hV,
      ?_⟩
    ext z
    simp only [Point.overOpen, Opens.mem_inf, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, mat]
    tauto
  have hopen : IsOpen {w : Bundle.TotalSpace (Fin r → K) Z₁.Fiber |
      w.proj ∈ Point.overOpen (U (.inl i)) ∩ Point.overOpen (U (.inr j))} :=
    ((Point.isOpen_overOpen (U (.inl i))).inter (Point.isOpen_overOpen (U (.inr j)))).preimage
      (FiberBundle.continuous_proj (Fin r → K) Z₁.Fiber)
  have hv_mem : v ∈ {w : Bundle.TotalSpace (Fin r → K) Z₁.Fiber |
      w.proj ∈ Point.overOpen (U (.inl i)) ∩ Point.overOpen (U (.inr j))} :=
    ⟨a₁.mem_indexAt v.proj, a₂.mem_indexAt v.proj⟩
  have h1 : ContinuousAt (fun w : Bundle.TotalSpace (Fin r → K) Z₁.Fiber =>
      (mat (.inl i) (.inr j) w.proj).mulVecCLM) v :=
    (hmat_cont.continuousAt (((Point.isOpen_overOpen (U (.inl i))).inter
      (Point.isOpen_overOpen (U (.inr j)))).mem_nhds hv_mem)).comp
      (FiberBundle.continuous_proj (Fin r → K) Z₁.Fiber).continuousAt
  have h2 : ContinuousAt (fun w : Bundle.TotalSpace (Fin r → K) Z₁.Fiber =>
      (Z₁.localTriv i w).2) v :=
    continuous_snd.continuousAt.comp ((Z₁.localTriv i).continuousOn.continuousAt
      ((Z₁.localTriv i).open_source.mem_nhds hv₁))
  have hprod : ContinuousAt (fun w : Bundle.TotalSpace (Fin r → K) Z₁.Fiber =>
      (mat (.inl i) (.inr j) w.proj).mulVecCLM (Z₁.localTriv i w).2) v :=
    h1.clm_apply h2
  refine hprod.congr ?_
  filter_upwards [hopen.mem_nhds hv_mem] with w hw
  have hw₁ : w.proj ∈ Point.overOpen (U (.inl i)) := hw.1
  have hw₂ : w.proj ∈ Point.overOpen (U (.inr j)) := hw.2
  have hw₁' : w.proj ∈ Point.overOpen (U (.inl (a₁.indexAt w.proj))) := a₁.mem_indexAt w.proj
  have hw₂' : w.proj ∈ Point.overOpen (U (.inr (a₂.indexAt w.proj))) := a₂.mem_indexAt w.proj
  rw [VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply,
    topologicalVectorBundleOnPoints_indexAt, topologicalVectorBundleOnPoints_indexAt,
    hZ₁_coord, hZ₂_coord]
  let v₀ : Fin r → K := w.snd
  change (mat (.inl i) (.inr j) w.proj).mulVecCLM
      ((mat (.inl (a₁.indexAt w.proj)) (.inl i) w.proj).mulVecCLM v₀) =
    (mat (.inr (a₂.indexAt w.proj)) (.inr j) w.proj).mulVecCLM
      ((mat (.inl (a₁.indexAt w.proj)) (.inr (a₂.indexAt w.proj)) w.proj).mulVecCLM v₀)
  rw [Matrix.mulVecCLM_apply, Matrix.mulVecCLM_apply, Matrix.mulVecCLM_apply,
    Matrix.mulVecCLM_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hcomp _ _ _ w.proj hw₁' hw₁ hw₂, hcomp _ _ _ w.proj hw₁' hw₂' hw₂]

end HodgeAtoms
