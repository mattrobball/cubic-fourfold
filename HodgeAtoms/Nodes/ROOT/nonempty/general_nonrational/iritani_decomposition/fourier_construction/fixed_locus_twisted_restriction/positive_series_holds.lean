module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_arm_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_close
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_nodes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_normal_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_base_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_fix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_middle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_joint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_summand_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_exists
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms
open HodgeAtoms.Stack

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
  schemeStack_isDeligneMumford T

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local instance_reducible] schemeStack
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" => splitTorusOver base (ULift.{0} (Fin 1))
attribute [local instance] degreeStableMapProperty_isClosed
local notation "MX(" Y "," k "," degA ")" =>
    (
      ⟨(degreeStableMapProperty Y k degA).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k degA,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k degA⟩ : FppfSliceStack base)


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

local notation "aM(" X "," s ")" => sliceExtensionDmStackGroupAction (X).property.1 (X).property.2 s
local notation "ic(" T "," F "," X "," A "," inc ")" =>
  coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) (F).val) X A inc


open scoped MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "h₀" => (schemeStack_isDeligneMumford base).isAlgebraicStack
local notation "dmM(" Y "," k "," degA ")" => (stableMapDMRealization_properties.{0} Y k degA).2.2.2.1
local notation "dmG(" Y "," k "," degA ")" =>
  groupSchemeActionProduct_isDeligneMumford T₁ M(Y,k,degA) dmM(Y,k,degA)
local notation "algV" => (groupSchemeActionProduct_isDeligneMumford T₁ Base(base) (schemeStack_isDeligneMumford base)).isAlgebraicStack
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "pt₀" => Base(base)
local notation "out(" F ")" => (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) :
  StackOver.Hom (OnBase F) pt₀)
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "IsoT" => (Iso₀).hom.hom.hom
local notation "TV" => (Torus).X
local notation "TZ" => (splitTorusOver SpecC (ULift.{0} (Fin 1))).X
local notation "Rep(" Y ")" => (⟨schemeStack (Over.left Y),schemeStackMap (Over.hom Y)⟩ : StackOver SpecC)
local notation "sd(" Y ")" => schemeStack_isDeligneMumford Y
local notation "bas" => (sd(SpecC)).isAlgebraicStack

open TauCeti.SheafOfModules
open scoped ZeroObject
local notation "L(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

local notation "wt" => Fin 1 →₀ ℤ
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))

local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pretriangulated AlgebraicTopology.Singular
open HodgeAtoms.BigJAssembly
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _
local notation "dn[" b "]" => Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) b
local notation "mon(" Q "," z "," κ ")" => fun R u =>
    (Scheme.Γ.map ((((Q).toBase.vcomp (schemeStackMap (Over.Hom.left z))).app
      ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial base κ)

local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M

/-- At every test stack over an ordered gluing the weights of the centre, of the arms, of the nodes
and of the total fit in the moving diagram at every nonzero character, and the marks survive on the
glued curve at one normalized section loop. -/
theorem BigJAssembly.positiveSeries : BigJAssembly.PositiveSeries := by
  constructor
  refine fun Y F actBase i hi Wt hw V hv cover ζ hzeta hcover z hz AX AF hk hkF cell hZ actY αY aY bY cov hp node
    hTor n m h u σ d β total card sumEq change refineA hch hrr Dₐ evA compA arm parts sums data
    UC E₀ p e ep cot hcot isoE X hXX cn a prod pK projA pD cellC cellA normals en gl tag lift glued
    τ δ hτ hc emb hem hwt D ev comp I actS hs mu E marked θ hθ e₁ desc
    P curve hf U A ha e₀ hr₀ e₂ e₃ Θ fam Q hQ gp w inc c => ?_
  subst ep
  let K := AX.cotangentObject (SDM Y.scheme) h₀
  let pt := (z ≫ IsoT) ≫ cover.hom.hom
  let cnt := fun j => (Finset.univ.filter fun a => σ a = u j).card
  obtain ⟨ln,hln,-,-,-,hpos,hzero⟩ := node
  -- the arms
  let instY : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
  choose ra pieceA using fun j => (
    bigJFixed_series_arm_piece (restricted := CategoryTheory.Mod.scalarRestriction (refineA j).hom.hom Y.over) Y hTor (cnt j) (β j) z hz cover (change j) (refineA j) AX hk (Iso.refl K)
      hZ actY αY (evA j) (arm j) (parts j) (sums j) (data j))
  -- the total
  let instTotal : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
  let i₀ := ic(T₁,I.stack,MX(Y,h+1,total),(stableMapEquivariantChowStack Y T₁ hTor (h+1) total (𝟙 T₁)).action,
    I.equivariant).left
  have : ConnectedSpace (StackPoints (OnBase I.stack).X) := bigJFixed_cap_connected I.isComponent
  obtain ⟨rt,pieceT⟩ := bigJFixed_series_piece P curve AX (Iso.refl K) pt hZ actY αY E.underlying.presentation
    E.underlying.morphism (e₀.hom ≫ A.homotopyFiber.inclusion) U.transitivity
    (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') I.stack I.isDM.1 i₀ e₁ e₂ e₃ Θ hk z hz τ emb hwt
    (mkSplitTorusWeightSummandsObjData 1 I.stack I.isDM.1 _ e₁)
    (fun l => bigJFixed_pulled_summand_perfect P.theory.hM I.isDM.1 i₀ (bigJFixed_obstruction_perfect E.underlying) _ _)
    (fun l => bigJFixed_pulled_summand_perfect P.theory.hM I.isDM.1 i₀
      (bigJFixed_obstruction_perfect P.theory.pot) _ _)
  obtain ⟨P₂⟩ := exists_prestableTheory F (m+1) d
  let Lψ := fun l => PB (eqToHom (congrArg StackOver.toOver e)).left (cot l)
  let xF := fun {Q : StackOver SpecC} (inq : StackOver.Hom Q (OnBase X)) =>
    (cmp inq real(X,F,m+1,d,sliceMapOfStackOverHom cn) : StackOver.Hom Q M(F,m+1,d))
  let morph := fun {Q : StackOver SpecC} (inq : StackOver.Hom Q (OnBase X)) =>
    (inq.left.vcomp pD).vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left
  have cF : ∀ {Q : StackOver SpecC} (inq : StackOver.Hom Q (OnBase X)),
      Nonempty Cell(Q.X,M(F,m+1,d).X;(xF inq).left,morph inq) := fun {Q} inq => by
    obtain ⟨c⟩ := bigJFixed_series_cell inq cn pD cellC
    exact ⟨c ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (inq.left.vcomp pD)).symm⟩
  let iN := fun a : Wt => dn[-(a.val • ζ)]
  obtain ⟨u₀,hu',hu⟩ := bigJFixed_point_section Q (Tor).X (MonObj.one (X := (Tor).X))
  obtain ⟨sQ,hq,hsQ⟩ := bigJFixed_point_section Q (Tor).X z
  have res := bigJFixed_series_close ((IsoT).left ≫ cover.hom.hom.left) AX (Iso.refl K) hk z hz pt hZ actY αY
    i u σ d β total X (sliceMapOfStackOverHom cn) _ gl tag lift glued sumEq card (bigJFixed_series_fix hv)
    (fun {Q} hQ gp u₀ _ _ sQ hsQ hq {r Δ₁} g => bigJFixed_series_middle hQ z cover AX (Iso.refl K) aY bY hZ
      actY αY ⟨gp⟩ hk cov hp sQ u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) hsQ g)
    Lψ hcot (fun l => bigJFixed_series_psi_rank F (m+1) d l (stableMapDMRealization_dm F (m+1) d) _ (hcot l))
    (fun l => PB pD (cot l)) (fun j l => PB pK (PB (projA j) ((parts j).line l)))
    (fun j l => stackFiniteLocallyFree_pullback_rank _ _ 1
      (stackFiniteLocallyFree_pullback_rank _ _ 1 ((parts j).one l)))
    (fun j l => dn[(parts j).weight l])
    (fun {Q} inq l => bigJFixed_series_line e inq.left pD (xF inq).left (cF inq) (cot l)) ra
    (fun {Q} hQ inq j i => (dmStackDerivedPullback (inq.left.vcomp (pK.vcomp (projA j))) (arm j).isDM.1 hQ.1).obj
      (Function.extend (parts j).s (sums j) (fun _ => 0) i))
    (fun j {Q} hQ gp O inq u₀ hu hu' sQ hsQ hq => pieceA j hQ gp O (cmp inq (a j)) u₀ hu hu' sQ hsQ hq _
      (bigJFixed_series_arm_cell (arm j) inq (a j)).some inq.left pK (projA j)
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) inq.left (cellA j).some ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) inq.left pK (projA j)).symm))
    (fun {Q} hQ inq i => (dmStackDerivedPullback (morph inq) (stableMapDMRealization_dm F (m+1) d).1 hQ.1).obj
      (Function.extend iN (fun a => complexDual ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism UC.proj
        (stableMapDMRealization_dm F (m+1) d).1 UC.isDeligneMumford)).obj
        ((dmStackDerivedPullback UC.f (SDM F.scheme) UC.isDeligneMumford).obj
          ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack F.scheme)) 0).obj
            ((normalChartEtaleModule F.scheme).obj (V a).obj))))) (fun _ => 0) i))
    (fun {Q} hQ inq => ⟨_,_,bigJFixed_centre_joint hQ (complexDual K) pt hZ actY αY (xF inq) P₂ i UC
      (stableMapDMRealization_dm F (m+1) d).1 (morph inq) (cF inq).some z hw V ζ hzeta ln hln hpos hzero⟩)
    (fun {Q} inq j => Function.extend iN (fun a => PB inq.left (PB pD (normals (u j).castSucc a)))
      (fun _ => stackFiniteLocallyFree_zero _))
    (fun {Q} hQ inq => bigJFixed_series_nodes hQ (SDM Y.scheme) K pt hZ actY αY i u σ d β total X
      (sliceMapOfStackOverHom cn) _ gl tag lift glued inq z ln hln hw ζ hzeta V hpos hzero E₀ isoE e hXX.1
      (stableMapDMRealization_dm F (m+1) d).1 (SDM _) inq.left pD normals en
      (fun j => bigJFixed_series_normal_cell d X inq cn pD cellC e (u j).castSucc)
      (fun j => bigJFixed_series_base_cell d (xF inq) (u j).castSucc))
    P curve i₀ rt
    (fun {Q} hQ w i A₀ => ∀ j, emb j = i → Nonempty ((dmStackDerivedPullback w.left I.isDM.1 hQ.1).obj
      ((mkSplitTorusWeightSummandsObjData 1 I.stack I.isDM.1 _ e₁).summand (Multiplicative.ofAdd j)) ≅ A₀))
    (fun {Q} hQ w i A₀ => i ∉ Set.range emb → IsZero A₀)
    (fun {Q} hQ gp O inq w c u₀ hu hu' sQ hsQ hq => by
      obtain ⟨V₀,hV,v,hvV,actv⟩ := fam hQ w u₀ hu sQ hsQ hq _ c
      exact ⟨V₀,hV,v,hvV,pieceT hQ gp _ O w c v actv⟩)
    hQ gp inc w c u₀ hu hu' sQ hsQ hq
  exact ⟨res.1,u₀,hu,hu',sQ,hsQ,hq,res.2⟩

end HodgeAtoms
