module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_basis
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_basis
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open CategoryTheory.Functor.Monoidal
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))
local notation "Oet[" X "]" => structureSheafCommRing (St[X])
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory (F := St[Y]) (G := St[X])) f g

set_option cleanup.letToHave false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- The underlying arrow of the restricted frame is the pullback of the
original frame followed by the comparison of the two pullbacks. -/
theorem bigJFixed_origin_trivialization_hom {N Q : StackInGroupoids.{0}} (hN : IsDeligneMumford N)
    (hQ : IsDeligneMumford Q) (Z : Scheme.{0}) (R : CommRingCat.{0})
    (n : St[schemeStack Z] ⟶ St[N]) (z : St[Q] ⟶ St[N]) (a : Spec R ⟶ Z)
    (t : St[schemeStack (Spec R)] ⟶ St[Q]) (ν : sm(a;Spec R,Z) ≫ n ≅ t ≫ z)
    (L : Mod[N]) (F : 𝟙_ Mod[schemeStack Z] ≅ (P(E[n,hN,DM[Z]])).obj L) :
  let u := sm(a;Spec R,Z)
  let P₀ := modulePullback.{1} _ _ E[u,DM[Z],DM[Spec R]]
  letI := modulePullbackMonoidal.{1} _ _ E[u,DM[Z],DM[Spec R]]
  let κ := (etaleModuleCompIso n u hN DM[Z] DM[Spec R]).symm ≪≫
    etaleModuleTwoIso ν hN DM[Spec R] ≪≫ etaleModuleCompIso z t hN hQ DM[Spec R]
  (bigJFixed_origin_trivialization hN hQ Z R n z a t ν L F).hom =
    ((εIso P₀).hom ≫ P₀.map F.hom) ≫ κ.hom.app L := by
  intro u P₀ κ
  unfold bigJFixed_origin_trivialization
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom]
  rfl
end HodgeAtoms.Stack
