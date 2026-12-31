module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_power
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- The coproduct property identifies the prescribed sum map as an isomorphism. -/
theorem bigJFixed_cotan_biproduct {C : Type*} [Category* C] [Preadditive C]
    {n : ℕ} {X : Fin n → C} [HasBiproduct X] {Y : C}
    (u : ∀ i, X i ⟶ Y)
    (h : ∀ G : C, ∀ a : ∀ i, X i ⟶ G, ∃! w : Y ⟶ G, ∀ i, u i ≫ w = a i) :
    IsIso (biproduct.desc u) := by
  obtain ⟨w,hw,_⟩ := h _ (biproduct.ι X)
  refine ⟨⟨w,?_,?_⟩⟩
  · apply biproduct.hom_ext'
    intro i
    rw [← Category.assoc,biproduct.ι_desc,hw,Category.comp_id]
  · exact (h Y u).unique (fun i => by rw [← Category.assoc,hw,biproduct.ι_desc])
      (fun i => Category.comp_id _)

/-- After pullback to a test stack the projection differentials exhibit the
cotangent object of a power as a direct sum. Each component followed by the
test differential is exactly the differential along that coordinate. -/
theorem bigJFixed_power_cotangent (Y : Over SC) [Smooth Y.hom] (n : ℕ)
    (P : RelativeDmCotangentPresentation (sm Y.hom))
    (L : RelativeDmCotangentPresentation (sm (schemePower Y n).hom))
    {W D : StackInGroupoids.{0}} (hW : IsDeligneMumford W) (hD : IsAlgebraicStack D)
    (k : St W ⟶ St D) (N : RelativeDmCotangentPresentation k)
    (t : St W ⟶ rep (schemePower Y n).left) (b : St D ⟶ rep SC)
    (e : t ≫ sm (schemePower Y n).hom ≅ k ≫ b)
    (ei : ∀ i : Fin n, (t ≫ sm pr(Y,n,i)) ≫ sm Y.hom ≅ k ≫ b) :
    let Z := schemePower Y n
    let ep := fun i : Fin n => (bigJFixed_cotan_cell pr(Y,n,i) Y.hom Z.hom
      (WidePullback.π_arrow _ _)).some
    let F := dmStackDerivedPullback t (dm Z.left) hW
    let A := P.cotangentObject (dm Y.left) bas
    let X := fun i => (dmStackDerivedPullback (t ≫ sm pr(Y,n,i)) (dm Y.left) hW).obj A
    let B := F.obj (L.cotangentObject (dm Z.left) bas)
    let cmp : ∀ i, X i ⟶ B := fun i =>
      (dmDerivedPullbackCompIso (sm pr(Y,n,i)) t (dm Y.left) (dm Z.left) hW).hom.app A ≫
      F.map (RelativeDmCotangentDescent (dm Y.left) (dm Z.left) bas bas
        (sm Y.hom) (sm Z.hom) (sm pr(Y,n,i)) (𝟙 _) (ep i) P L).val
    (∀ G : DerivedCategory (DifferentialStackModules W), ∀ a : ∀ i, X i ⟶ G,
      ∃! w : B ⟶ G, ∀ i, cmp i ≫ w = a i) ∧
    (∀ i, cmp i ≫ (RelativeDmCotangentDescent (dm Z.left) hW bas hD
      (sm Z.hom) k t b e L N).val =
      (RelativeDmCotangentDescent (dm Y.left) hW bas hD
        (sm Y.hom) k (t ≫ sm pr(Y,n,i)) b (ei i) P N).val) ∧
    IsIso (biproduct.desc cmp) := by
  intro Z ep F A X B cmp
  have : F.Additive := dmStackDerivedPullback_additive t (dm Z.left) hW
  have hu (G : DerivedCategory (DifferentialStackModules W)) (a : ∀ i, X i ⟶ G) :
      ∃! w : B ⟶ G, ∀ i, cmp i ≫ w = a i := by
    let j := fun i => (dmDerivedPullbackCompIso (sm pr(Y,n,i)) t (dm Y.left) (dm Z.left) hW).app A
    obtain ⟨w,hw,uniq⟩ := bigJFixed_cotan_power Y P n L ep F G (fun i => (j i).inv ≫ a i)
    refine ⟨w,fun i => ?_,fun v hv => uniq v (fun i => ?_)⟩
    · unfold cmp
      erw [Category.assoc,hw]
      exact (j i).hom_inv_id_assoc _
    · rw [← hv i]
      unfold cmp
      erw [Category.assoc (j i).hom _ v]
      exact ((j i).inv_hom_id_assoc _).symm
  refine ⟨hu,fun i => ?_,bigJFixed_cotan_biproduct cmp hu⟩
  unfold cmp
  erw [Category.assoc]
  exact (bigJFixed_cotan_paste hW hD pr(Y,n,i) t b (ep i) e (ei i) P L N).symm

end HodgeAtoms
