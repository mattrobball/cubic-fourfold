module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_retract_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.retract_pull_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_triangle
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

set_option cleanup.letToHave false in
/-- **The node retract of a power, coordinate by coordinate.** For a map `i : F ⟶ Y` of
smooth schemes with a retract `P` of cotangent objects whose retraction is the cotangent
map of `i`, and the dual retract `R` on `F`: the cotangent map of the power map `J` has a
section `l`; after pullback along any `u`, the dual of the pulled back cotangent object of
the power of `Y` and the dual of the cotangent object of the power of `F` are direct sums
over the coordinates, and every retract `M` given by the duals of `l` and of the cotangent
map of `J` is, in these coordinates, the direct sum of the pulled back retracts `R`. -/
theorem bigJFixed_power_node_retract (Y F : Over SC) [Smooth Y.hom] [Smooth F.hom] (i : F ⟶ Y)
    (PY : RelativeDmCotangentPresentation (sm Y.hom))
    (PF : RelativeDmCotangentPresentation (sm F.hom))
    (ci : (sm i.left ≫ sm Y.hom : rep F.left ⟶ rep SC) ≅ sm F.hom ≫ 𝟙 (rep SC))
    (P : Retract (PF.cotangentObject (dm F.left) bas) ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (PY.cotangentObject (dm Y.left) bas)))
    (hP : P.r = (RelativeDmCotangentDescent (dm Y.left) (dm F.left) bas bas (sm Y.hom) (sm F.hom) (sm i.left) (𝟙 _) (ci) PY PF).val)
    {BY : D[schemeStack Y.left]} (hBY : IsBundleComplex BY) (φY : BY ≅ (PY.cotangentObject (dm Y.left) bas))
    (hKF : IsBundleComplex (PF.cotangentObject (dm F.left) bas))
    (e : (dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY) ≅ complexDual ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (PY.cotangentObject (dm Y.left) bas)))
    (R : Retract (complexDual (PF.cotangentObject (dm F.left) bas)) ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY)))
    (hRi : R.i = complexDualMap P.r ≫ e.inv) (hRr : R.r = e.hom ≫ complexDualMap P.i)
    (n : ℕ) (J : schemePower F n ⟶ schemePower Y n)
    (hk : ∀ k : Fin n, (sm pr(F,n,k) ≫ sm i.left : rep (schemePower F n).left ⟶ rep Y.left) =
      sm J.left ≫ sm pr(Y,n,k))
    (LY : RelativeDmCotangentPresentation (sm (schemePower Y n).hom))
    (LF : RelativeDmCotangentPresentation (sm (schemePower F n).hom))
    (cJ : (sm J.left ≫ sm (schemePower Y n).hom : rep (schemePower F n).left ⟶ rep SC) ≅
      sm (schemePower F n).hom ≫ 𝟙 (rep SC))
    {K : D[schemeStack (schemePower Y n).left]} (hK : IsBundleComplex K)
    (φX : K ≅ LY.cotangentObject (dm (schemePower Y n).left) bas)
    {Ω0 : D[schemeStack (schemePower F n).left]} (φ : Ω0 ≅ LF.cotangentObject (dm (schemePower F n).left) bas)
    {Bs : StackInGroupoids.{0}} (hB : IsDeligneMumford Bs)
    (u : St Bs ⟶ rep (schemePower F n).left) :
    let epF := fun k : Fin n => (bigJFixed_cotan_cell pr(F,n,k) F.hom (schemePower F n).hom
      (WidePullback.π_arrow _ _)).some
    let epY := fun k : Fin n => (bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom
      (WidePullback.π_arrow _ _)).some
    let KY := PY.cotangentObject (dm Y.left) bas
    let KF := PF.cotangentObject (dm F.left) bas
    let uF := fun k : Fin n =>
      (RelativeDmCotangentDescent (dm F.left) (dm (schemePower F n).left) bas bas (sm F.hom) (sm (schemePower F n).hom) (sm pr(F,n,k)) (𝟙 _) (epF k) PF LF).val
    let uY := fun k : Fin n =>
      (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y n).left) bas bas (sm Y.hom) (sm (schemePower Y n).hom) (sm pr(Y,n,k)) (𝟙 _) (epY k) PY LY).val
    let DJ := (RelativeDmCotangentDescent (dm (schemePower Y n).left) (dm (schemePower F n).left) bas bas (sm (schemePower Y n).hom) (sm (schemePower F n).hom) (sm J.left) (𝟙 _) (cJ) LY LF).val
    let θ := fun k : Fin n =>
      ((dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left)
        (dm (schemePower F n).left)).app KY).symm ≪≫
      eqToIso (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left =>
        (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj KY) (hk k)) ≪≫
      (dmDerivedPullbackCompIso (sm pr(Y,n,k)) (sm J.left) (dm Y.left) (dm (schemePower Y n).left)
        (dm (schemePower F n).left)).app KY
    let C := (dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY)
    let A := (dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj KY
    let pj := dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)
    let pu := dmStackDerivedPullback u (dm (schemePower F n).left) hB
    let pp := fun k : Fin n =>
      dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)
    let dP := dualPullback (dm (schemePower Y n).left) (dm (schemePower F n).left) (sm J.left) K
    let cu := (dmDerivedPullbackCompIso (sm J.left) u (dm (schemePower Y n).left) (dm (schemePower F n).left)
      hB).hom.app (complexDual K)
    ∃ l : Ω0 ⟶ pj.obj K, l ≫ pj.map φX.hom ≫ DJ = φ.hom ∧
    ∃ (pT : ∀ k, complexDual Ω0 ⟶ (pp k).obj (complexDual KF))
      (ρ : ∀ k, complexDual (pj.obj K) ⟶ (pp k).obj C),
      (∀ k, pT k ≫ dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) KF =
        complexDualMap (uF k ≫ φ.inv)) ∧
      (∀ k, ρ k ≫ (pp k).map e.hom ≫
          dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) A =
        complexDualMap (((θ k).hom ≫ pj.map (uY k)) ≫ pj.map φX.inv)) ∧
    ∃ (σ : (dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).obj (complexDual K) ≅
        ⨁ fun k => pu.obj ((pp k).obj C))
      (τ : pu.obj (complexDual Ω0) ≅ ⨁ fun k => pu.obj ((pp k).obj (complexDual KF))),
      (∀ k, σ.hom ≫ biproduct.π _ k = cu ≫ pu.map (dP ≫ ρ k)) ∧
      (∀ k, τ.hom ≫ biproduct.π _ k = pu.map (pT k)) ∧
      ∀ M : Retract (pu.obj (complexDual Ω0))
          ((dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).obj (complexDual K)),
        M.r = cu ≫ pu.map (dP ≫ complexDualMap l) →
        M.i ≫ cu ≫ pu.map dP = pu.map (complexDualMap (pj.map φX.hom ≫ DJ ≫ φ.inv)) →
        M.r ≫ τ.hom = σ.hom ≫ biproduct.map (fun k => pu.map ((pp k).map R.r)) ∧
        M.i ≫ σ.hom = τ.hom ≫ biproduct.map (fun k => pu.map ((pp k).map R.i)) := by
  intro epF epY KY KF uF uY DJ θ C A pj pu pp dP cu
  have hσ0 : P.i ≫ (RelativeDmCotangentDescent (dm Y.left) (dm F.left) bas bas (sm Y.hom) (sm F.hom) (sm i.left) (𝟙 _) (ci) PY PF).val = 𝟙 _ := hP ▸ P.retract
  obtain ⟨s, hs, hC1, hC2⟩ :=
    bigJFixed_power_components Y F i PY PF ci P.i hσ0 n J hk LY LF cJ
  have hKY : IsBundleComplex KY := by
    obtain ⟨T, hT, ⟨f⟩⟩ := hBY
    exact ⟨T, hT, ⟨φY.symm ≪≫ f⟩⟩
  have hA : IsBundleComplex A :=
    isBundleComplex_pullback (dm F.left) (dm Y.left) (sm i.left) hKY
  have iν : ∀ k : Fin n, IsIso (dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) KF) :=
    fun k => bigJFixed_dualPullback_isIso (dm (schemePower F n).left) (dm F.left) (sm pr(F,n,k)) hKF
  have iκ : ∀ k : Fin n, IsIso (dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) A) :=
    fun k => bigJFixed_dualPullback_isIso (dm (schemePower F n).left) (dm F.left) (sm pr(F,n,k)) hA
  have idP : IsIso dP :=
    bigJFixed_dualPullback_isIso (dm (schemePower F n).left) (dm (schemePower Y n).left) (sm J.left) hK
  let dKF := fun k : Fin n => dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) KF
  let dA := fun k : Fin n => dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) A
  let ν := fun k : Fin n => @asIso _ _ _ _ (dKF k) (iν k)
  let κ := fun k : Fin n => (pp k).mapIso e ≪≫ @asIso _ _ _ _ (dA k) (iκ k)
  have hQr : ∀ k, (pp k).map R.r ≫ (ν k).hom =
      (κ k).hom ≫ complexDualMap ((pp k).map P.i) := fun k =>
    ((congrArg (fun z => (pp k).map z ≫ dKF k) hRr).trans
      (congrArg (· ≫ dKF k) ((pp k).map_comp _ _))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((pp k).map e.hom ≫ ·)
          (dualPullback_naturality (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) P.i)).trans
          (Category.assoc _ _ _).symm))
  have hQi : ∀ k, (pp k).map R.i ≫ (κ k).hom =
      (ν k).hom ≫ complexDualMap ((pp k).map P.r) := fun k =>
    ((congrArg (fun z => (pp k).map z ≫ (pp k).map e.hom ≫ dA k) hRi).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ dA k) (((pp k).map_comp _ _).symm.trans
          (congrArg (pp k).map ((Category.assoc _ _ _).trans
            ((congrArg (complexDualMap P.r ≫ ·) e.inv_hom_id).trans
              (Category.comp_id _)))))))).trans
      (dualPullback_naturality (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) P.r)
  have hF : IsIso (biproduct.desc uF) :=
    bigJFixed_cotan_biproduct uF (fun G a => bigJFixed_cotan_power F PF n LF epF (𝟭 _) G a)
  have : pj.Additive := dmStackDerivedPullback_additive _ _ _
  let m := fun k : Fin n => (θ k).hom ≫ pj.map (uY k)
  have hm : IsIso (biproduct.desc m) := by
    refine bigJFixed_cotan_biproduct m (fun G a => ?_)
    obtain ⟨w, hw, uniq⟩ :=
      bigJFixed_cotan_power Y PY n LY epY pj G (fun k => (θ k).inv ≫ a k)
    refine ⟨w, fun k => ?_, fun v hv => uniq v (fun k => ?_)⟩
    · exact (Category.assoc _ _ _).trans
        ((congrArg ((θ k).hom ≫ ·) (hw k)).trans ((θ k).hom_inv_id_assoc _))
    · exact ((θ k).inv_hom_id_assoc _).symm.trans
        (congrArg ((θ k).inv ≫ ·) ((Category.assoc _ _ _).symm.trans (hv k)))
  have C2 : ∀ k, m k ≫ DJ = (pp k).map P.r ≫ uF k := fun k => by
    rw [hP]
    exact (Category.assoc _ _ _).trans (hC2 k)
  obtain ⟨pT, ρ, h1, h2, iT, iK, E1, E2⟩ :=
    bigJFixed_dual_retract_split (M := schemeStack (schemePower F n).left) uF φ s DJ (pj.mapIso φX) m
      (fun k => (pp k).map P.i) (fun k => (pp k).map P.r) hC1 C2 ν κ
      (fun k => (pp k).map R.r) (fun k => (pp k).map R.i) hQr hQi hF hm
  let l : Ω0 ⟶ pj.obj K := φ.hom ≫ s ≫ pj.map φX.inv
  have hl : l ≫ pj.map φX.hom ≫ DJ = φ.hom := by
    have a1 : pj.map φX.inv ≫ pj.map φX.hom ≫ DJ = DJ := by
      rw [← Category.assoc, ← pj.map_comp, φX.inv_hom_id, pj.map_id, Category.id_comp]
    exact (Category.assoc _ _ _).trans ((congrArg (φ.hom ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (s ≫ ·) a1).trans hs))).trans (Category.comp_id _))
  obtain ⟨σ, τ, hσ, hτ, H⟩ := bigJFixed_retract_pull_stack
    (M := schemeStack (schemePower F n).left) (M' := Bs) pu
    (dmStackDerivedPullback_additive _ _ _) pT dP idP ρ iT iK
    (fun k => (pp k).map R.r) (fun k => (pp k).map R.i)
    ((dmDerivedPullbackCompIso (sm J.left) u (dm (schemePower Y n).left)
      (dm (schemePower F n).left) hB).app (complexDual K))
  refine ⟨l, hl, pT, ρ, h1, h2, σ, τ, hσ, hτ, fun M hr hi => H M.r M.i (fun k => ?_)
    (fun k => ?_)⟩
  · have q : (dP ≫ complexDualMap l) ≫ pT k = (dP ≫ ρ k) ≫ (pp k).map R.r :=
      (Category.assoc _ _ _).trans ((congrArg (dP ≫ ·) (E1 k)).trans (Category.assoc _ _ _).symm)
    exact (congrArg (· ≫ pu.map (pT k)) hr).trans ((Category.assoc _ _ _).trans
      (congrArg (cu ≫ ·) ((pu.map_comp _ _).symm.trans (congrArg pu.map q))))
  · exact (congrArg (fun z => M.i ≫ cu ≫ z) (pu.map_comp dP (ρ k))).trans
      (((congrArg (M.i ≫ ·) (Category.assoc _ _ _)).symm.trans
        (Category.assoc _ _ _).symm).trans
        ((congrArg (· ≫ pu.map (ρ k)) hi).trans
          ((pu.map_comp _ _).symm.trans (congrArg pu.map (E2 k)))))

end HodgeAtoms
