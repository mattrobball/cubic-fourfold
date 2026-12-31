module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_arrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_recell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_loop_recell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ground

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
open CategoryTheory.Bicategory

open TauCeti.AlgebraicGeometry.Spaces
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β




variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (P : PrestableTheory Y k β) (g : StackOver.Hom Q M(Y,k,β))
    {U : D[Q.X]}
    (ew : U ≅ (dmStackDerivedPullback g.left P.theory.hM hQ.1).obj
      ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))
    (v : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p))
    {G D₀ : D[Q.X]} (t : G ⟶ D₀) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (H : RelativeDmCotangentPresentation Q.toBase)
    (p : H.cotangentObject hQ.1 (SDM base).isAlgebraicStack ⟶ G)
    (m : D₀ ⟶ (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack)⟦(1 : ℤ)⟧)
    {D : StackOver base} (q : StackOver.Hom Q D) (γ : StackOver.Hom D P.base)
    (d : Cell(Q.X,P.B;g.left.vcomp P.p,q.left.vcomp γ.left))
    (hD : IsAlgebraicStack D.X) (R : RelativeDmCotangentPresentation q.left)
    (η : Cell(Q.X,D.X;q.left,q.left))

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- Over a cut, identify the tested domain and its loop with the
presentation over the composite. The corresponding obstruction map over
the cut base is obtained by change of base along the clutching map. The incoming absolute map is preserved. -/
theorem bigJFixed_based_recell
    (eQ : Cell(Q.X,schemeStack base;
        (Pseudofunctor.StrongTrans.id (St Q.X)).vcomp Q.toBase,q.left.vcomp D.toBase))
    (hm : bigJFixed_based_model hQ A φY P g ew v t l ψ H p m)
    (h : d ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η γ.left = v ≪≫ d)
    (F : RelativeDmCotangentPresentation ((q.left.vcomp γ.left).vcomp P.theory.b))
    (G' : RelativeDmCotangentPresentation (q.left.vcomp γ.left))
    (T' : StackCotangentTransitivityForComposite (q.left.vcomp γ.left)
      P.theory.b hQ.1 P.theory.hB (SDM base).isAlgebraicStack G' F)
    (W : StackCotangentTransitivityForComposite q.left γ.left hQ.1 hD P.theory.hB R G')
    (hF : F.base = schemeStackSmoothAtlas base) :
    let f := q.left.vcomp γ.left
    ∃ (a : G ≅ G'.cotangentObject hQ.1 P.theory.hB) (j : D₀ ≅ T'.pullback⟦(1 : ℤ)⟧),
      t ≫ j.hom = a.hom ≫ T'.transitivity ∧
      l ≫ a.hom = a.hom ≫ bigJFixed_loop_map (X := Q.X) (C := P.B) (D := P.B)
        (p := f) (q := f) hQ.1 P.theory.hB P.theory.hB (𝟙 _)
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f) ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η γ.left ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm) G' G' ∧
      bigJFixed_common_arrow hQ A φY P g ew q γ d hD R
        ((ψ ≫ a.hom) ≫ relativeDmCotangentChangeBaseMap γ.left _ W.chartComparison
          hQ.1 hD P.theory.hB) ∧
      (p ≫ a.hom) ≫ relativeDmCotangentChangeBaseMap γ.left _ W.chartComparison hQ.1 hD P.theory.hB =
        bigJFixed_loop_map (X := Q.X) (C := schemeStack base) (D := D.X)
          (p := Q.toBase) (q := q.left) hQ.1 (SDM base).isAlgebraicStack hD D.toBase eQ H R := by
  intro f
  obtain ⟨L,B,T,a,j,hB,ht,hl,hψ,e₀,_,hp,_⟩ := (bigJFixed_based_model_iff ..).mp hm
  let u := g.left.vcomp P.p
  let e := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) u) ≪≫ d ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm
  obtain ⟨hi,i,hi'⟩ := bigJFixed_domain_recell P.theory.b hQ.1 P.theory.hB
    (SDM base).isAlgebraicStack P.theory.hB_dim.2.1 e L G' B F T T' hB hF
  obtain ⟨hc,hv⟩ := bigJFixed_piece_loop_recell (Q := Q.X) (B := P.B) (D := D.X)
    (f := u) (q := q.left) (γ := γ.left) hQ.1 P.theory.hB hD d η v h L R G' W
  have paste {J K L M N O : D[Q.X]} {x : J ⟶ K} {y : L ⟶ M} {z : N ⟶ O}
      {a : K ⟶ M} {b : J ⟶ L} {c : M ⟶ O} {d : L ⟶ N}
      (h : x ≫ a = b ≫ y) (k : y ≫ c = d ≫ z) :
      x ≫ a ≫ c = (b ≫ d) ≫ z := by rw [reassoc_of% h, k, Category.assoc]
  have factor {J K L M N : D[Q.X]} (x : J ⟶ K) (a : K ⟶ L)
      {b : L ⟶ M} {c : M ⟶ N} {d : L ⟶ N} (h : b ≫ c = d) :
      (x ≫ a ≫ b) ≫ c = (x ≫ a) ≫ d := by simp only [Category.assoc, h]
  have he := bigJFixed_loop_ground (X := Q.X) (B := P.B) (D := D.X)
    (p := Q.toBase) (q := u) (s := q.left) (a := P.theory.b) (b := γ.left) (d := D.toBase)
    hQ.1 (SDM base).isAlgebraicStack P.theory.hB hD e₀
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) u) ≪≫ d) eQ
    (eqToIso (Over.w γ)) H L R
  have close {J K L M : D[Q.X]} {p : J ⟶ K} {a : K ⟶ L} {l : J ⟶ L}
      {c : L ⟶ M} {r : J ⟶ M} (hp : p ≫ a = l) (he : l ≫ c = r) :
      (p ≫ a) ≫ c = r := by rw [hp,he]
  exact ⟨a ≪≫ (@asIso _ _ _ _ _ hi), j ≪≫ i, paste ht hi', paste hl hv,
    (bigJFixed_common_arrow_iff ..).mpr ⟨L,ψ ≫ a.hom,hψ,factor ψ a.hom hc⟩,
    (factor p a.hom hc).trans (close hp he)⟩

end HodgeAtoms.Stack
