module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_amb
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_paste
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option quotPrecheck false
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- **The ambient equation of the node for the maps of the ordered curve.** In the coordinates of
the power, the section of the total curve is its restriction to the centre followed by the values at
the marks. When every value satisfies the cotangent descent equation of the target at its mark, the
section satisfies the cotangent descent equation of the power, for the structure map of the base of
the product followed by the identity. -/
theorem bigJFixed_ordered_amb (Y F : Over SC) [Smooth Y.hom] (i : F ⟶ Y)
    (PY : RelativeDmCotangentPresentation (sm Y.hom))
    {BY : D[schemeStack Y.left]} (hBY : IsBundleComplex BY) (φY : BY ≅ (PY.cotangentObject (dm Y.left) bas))
    (e : (dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY) ≅ complexDual ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (PY.cotangentObject (dm Y.left) bas)))
    (he : e.hom = dualPullback (dm Y.left) (dm F.left) (sm i.left) BY ≫
      complexDualMap ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).map φY.inv))
    (n : ℕ) (J : schemePower F n ⟶ schemePower Y n)
    (hk : ∀ k : Fin n, (sm pr(F,n,k) ≫ sm i.left : rep (schemePower F n).left ⟶ rep Y.left) =
      sm J.left ≫ sm pr(Y,n,k))
    (LY : RelativeDmCotangentPresentation (sm (schemePower Y n).hom))
    {K : D[schemeStack (schemePower Y n).left]}
    (φX : K ≅ LY.cotangentObject (dm (schemePower Y n).left) bas)
    {Bs : StackInGroupoids.{0}} (hB : IsDeligneMumford Bs)
    (u : St Bs ⟶ rep (schemePower F n).left)
    (ρ : ∀ k : Fin n, complexDual ((dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).obj K) ⟶ (dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).obj ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY)))
    (hρ : ∀ k : Fin n, ρ k ≫ (dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).map e.hom ≫
        dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (PY.cotangentObject (dm Y.left) bas)) =
      complexDualMap (((((dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left) (dm (schemePower F n).left)).app (PY.cotangentObject (dm Y.left) bas)).symm ≪≫ eqToIso (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left => (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj (PY.cotangentObject (dm Y.left) bas)) (hk k)) ≪≫ (dmDerivedPullbackCompIso (sm pr(Y,n,k)) (sm J.left) (dm Y.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).app (PY.cotangentObject (dm Y.left) bas)).hom ≫
        (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).map (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y n).left) bas bas (sm Y.hom) (sm (schemePower Y n).hom) (sm pr(Y,n,k)) (𝟙 _) ((bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom (WidePullback.π_arrow _ _)).some) PY LY).val) ≫ (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).map φX.inv))
    (σ : (dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).obj (complexDual K) ≅ ⨁ fun k => (dmStackDerivedPullback u (dm (schemePower F n).left) hB).obj ((dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).obj ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY))))
    (hσ : ∀ k, σ.hom ≫ biproduct.π _ k =
      (dmDerivedPullbackCompIso (sm J.left) u (dm (schemePower Y n).left) (dm (schemePower F n).left) hB).hom.app (complexDual K) ≫ (dmStackDerivedPullback u (dm (schemePower F n).left) hB).map (dualPullback (dm (schemePower Y n).left) (dm (schemePower F n).left) (sm J.left) K ≫ ρ k))
    {D : StackOver SC} (hD : IsAlgebraicStack D.X) (q : St Bs ⟶ St D.X)
    (N : RelativeDmCotangentPresentation q)
    {X : D[Bs]} (ψ : complexDual X ⟶ N.cotangentObject hB hD)
    {Aw : Fin (n+1) → D[Bs]} (rw' : ∀ i, X ⟶ Aw i)
    (bc : ∀ k : Fin n, Aw 0 ⟶ (dmStackDerivedPullback ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) (dm Y.left) hB).obj (complexDual BY))
    (hs : ∀ (k : Fin n) (d : St D.X ⟶ rep SC) (_ : Cell(D.X,schemeStack SC;D.toBase,d))
      (dt : Cell(Bs,schemeStack SC;((u ≫ sm J.left) ≫ sm pr(Y,n,k)) ≫ sm Y.hom,q ≫ d)),
      pullbackToDual hB (dm Y.left) ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) BY ≫ complexDualMap (rw' 0 ≫ bc k) ≫ ψ =
      (dmStackDerivedPullback ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) (dm Y.left) hB).map φY.hom ≫
        (RelativeDmCotangentDescent (dm Y.left) hB bas hD (sm Y.hom) q ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) d dt PY N).val)
    (c₃ : Cell(Bs,schemeStack SC;(u.vcomp (sm J.left)).vcomp (sm (schemePower Y n).hom),
      q.vcomp ((D.toBase : StackInGroupoids.Hom D.X (schemeStack SC)).vcomp (𝟙 (rep SC))))) :
    pullbackToDual hB (dm (schemePower Y n).left) (u.vcomp (sm J.left)) K ≫
        complexDualMap (biprod.lift (biproduct.lift (f := fun j : Fin n => Aw j.succ)
          (fun j => rw' j.succ)) (rw' 0) ≫ biprod.snd ≫ biproduct.lift (f := fun k => (dmStackDerivedPullback u (dm (schemePower F n).left) hB).obj ((dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).obj ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY)))) (fun k => bc k ≫
      ((dmDerivedPullbackCompIso (sm pr(Y,n,k)) (u ≫ sm J.left) (dm Y.left) (dm (schemePower Y n).left) hB).app (complexDual BY) ≪≫
        (dmDerivedPullbackCompIso (sm J.left) u (dm (schemePower Y n).left) (dm (schemePower F n).left) hB).app ((dmStackDerivedPullback (sm pr(Y,n,k)) (dm Y.left) (dm (schemePower Y n).left)).obj (complexDual BY)) ≪≫
        ((dmStackDerivedPullback u (dm (schemePower F n).left) hB).mapIso (((dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left) (dm (schemePower F n).left)).app (complexDual BY)).symm ≪≫ eqToIso (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left => (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj (complexDual BY)) (hk k)) ≪≫ (dmDerivedPullbackCompIso (sm pr(Y,n,k)) (sm J.left) (dm Y.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).app (complexDual BY))).symm).hom) ≫ σ.inv) ≫ ψ =
      (dmStackDerivedPullback (u.vcomp (sm J.left)) (dm (schemePower Y n).left) hB).map φX.hom ≫
        (RelativeDmCotangentDescent (dm (schemePower Y n).left) hB bas hD (sm (schemePower Y n).hom) q
          (u.vcomp (sm J.left)) ((D.toBase : StackInGroupoids.Hom D.X (schemeStack SC)).vcomp (𝟙 (rep SC))) c₃ LY N).val := by
  let b : St D.X ⟶ rep SC := D.toBase ≫ 𝟙 (rep SC)
  have ei : ∀ k : Fin n, ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) ≫ sm Y.hom ≅ q ≫ b := fun k =>
    Bicategory.associator (B := SchPseudofunctor.{0}) (u ≫ sm J.left) (sm pr(Y,n,k)) (sm Y.hom) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (u ≫ sm J.left)
        ((bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom (WidePullback.π_arrow _ _)).some ≪≫
          Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (sm (schemePower Y n).hom)) ≪≫ c₃
  refine bigJFixed_power_amb Y F i PY hBY φY e he n J hk LY φX hB u ρ hρ σ hσ hD q N b c₃ ei ψ
    (fun k => rw' 0 ≫ bc k) (fun k => hs k b (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) D.toBase).symm (ei k)) _ ?_
  intro k
  rw [biprod.lift_snd_assoc,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,biproduct.lift_π]
  exact (Category.assoc _ _ _).symm

end HodgeAtoms
