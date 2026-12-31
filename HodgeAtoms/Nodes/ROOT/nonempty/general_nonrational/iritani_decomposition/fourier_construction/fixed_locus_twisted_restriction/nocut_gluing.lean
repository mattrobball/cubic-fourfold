module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_curves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_family_transport
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
open Stack AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
set_option cleanup.letToHave false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p


open Pseudofunctor (CoGrothendieck)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- A gluing without arms only renumbers the central map and includes its target.
After pulling back by an inverse to the central projection, its universal curves
satisfy the cartesian and target comparisons for both obstruction theories. -/
theorem bigJFixed_nocut_gluing {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  [IsClosedImmersion f.left] {m h₀ : ℕ} (u : Fin 0 ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin 0 → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
  (X : FppfSliceStack S)
  (p : X.val ⟶ Degree(F, m+1, d))
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (glued : bigJFixed_isOrderedGluing f u σ d β total X p q α tag lift)
  (eq : (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = total)
  (free : ∀ i, (Finset.univ.filter fun a => σ a = i).card = 1)
  (w : StackOver.Hom (stableMapDMRealization F (m+1) d) (OnBase X))
  (cw : Cell((stableMapDMRealization F (m+1) d).X,(stableMapDMRealization F (m+1) d).X;
    (cmp w real(X,F,m+1,d,p)).left, 𝟙 (stableMapDMRealization F (m+1) d).X.toSchPseudofunctor)) :
    ∀ (A : PrestableTheory Y (h₀+1) total) (A₂ : PrestableTheory F (m+1) d),
      BigJFixedNocutGeometry f A A₂ (cmp w real(X,Y,h₀+1,total,α)).left := by
  obtain ⟨e,b,_,_,base,target,mark,nat⟩ :=
    bigJFixed_nocut_curves f u σ d β total X p q α tag lift glued eq free
  have hsize : h₀ = m := by simpa using Fintype.card_congr e
  subst h₀
  intro A A₂
  have h := bigJFixed_family_test f X α p e b nat base target
    (fun x j => (Iso.comp_inv_eq (b x)).mpr (mark x j).symm) w
  exact bigJFixed_nocut_models f A A₂ (cmp w real(X,Y,m+1,total,α)).left e
    (bigJFixed_nocut_family_transport f e _ _ cw h)
    (eqToIso (StackOver.Hom.comm (cmp w real(X,Y,m+1,total,α))))
end HodgeAtoms
