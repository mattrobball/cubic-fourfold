module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_ordered
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_ordered_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_point_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cotangent
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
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
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

local notation "S" => Spec (CommRingCat.of ℂ)
open Stack AlgebraicTopology.Singular
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

local notation "atQ(" j "," p ")" =>
  @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ j p


attribute [local irreducible] instCategoryDerivedCategory


open scoped MonoidalCategory ZeroObject
attribute [local irreducible] stackFiniteLocallyFree_toEtale

local notation "Tr" => (splitTorusOver base (ULift.{0} (Fin 1))).X
local notation "Wq(" Q ")" => StackOver.X (groupSchemeActionProduct Tr Q)


open DerivedCategory TauCeti.SheafOfModules HodgeAtoms.BigJAssembly
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M
open scoped ZeroObject

local notation "cnt(" σ "," u "," j ")" => Finset.card (Finset.univ.filter fun a => σ a = u j)
local notation "mon(" Q "," z "," κ ")" => fun R a =>
  (Scheme.Γ.map ((((Q).toBase.vcomp (schemeStackMap (Over.Hom.left z))).app
    ⟨op (Spec R)⟩).toFunctor.obj a).down.as.op) (splitTorusMonomial base κ)

variable {Y : SmoothProjectiveComplexVariety} {K : D[schemeStack Y.scheme]}
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (tY : (Tr).left ⟶ L₀.left)
    (T₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (φY : K ≅ T₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hK : IsBundleComplex K)
    (z₀ : Over.mk (𝟙 base) ⟶ Tr)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J) (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj (complexDual K))
    {F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
    [AlgebraicGeometry.IsClosedImmersion f.left] {n m h₀ : ℕ} (u : Fin (n+1) ↪ Fin m) (σ : Fin h₀ → Fin m)
    (d : H₂(F)) (β : Fin (n+1) → H₂(Y)) (total : H₂(Y)) (X : FppfSliceStack S)
    (p : X.val ⟶ Degree(F, m+1, d))
    (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
    (gl : X.val ⟶ Degree(Y, h₀+1, total))
    (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (lift : ∀ (U : Over S) j,
      MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
    (glued : bigJFixed_isOrderedGluing f u σ d β total X p q gl tag lift)
    (degree : (show H₂(Y) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = total)
    (free : ∀ i, i ∉ Set.range u → (Finset.univ.filter fun a => σ a = i).card = 1)
    (fix : ∀ (V : Scheme.{0}) (y : (St GP(L₀,Y)).obj ⟨op V⟩) (z : V ⟶ F.scheme),
      y.snd.down.as = z ≫ f.left →
        (((actY.smul.app ⟨op V⟩).toFunctor).obj y).down.as = y.snd.down.as)
    -- the curve families at every test stack
    (test : ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (_ : GeometricPoint Q.X)
      (u₀ : St Q.X ⟶ St Wq(Q))
      (_ : u₀.vcomp (actFst (G := Tr) Q.toBase) = Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tr)).left))
      (_ : u₀.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) = Pseudofunctor.StrongTrans.id (St Q.X))
      (sQ : St Q.X ⟶ St Wq(Q))
      (_ : sQ.vcomp (actFst (G := Tr) Q.toBase) = Q.toBase.vcomp (schemeStackMap z₀.left))
      (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) = Pseudofunctor.StrongTrans.id (St Q.X)) {k : ℕ} {δ₁ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ₁)),
      ∃ P : PrestableTheory Y k δ₁, (∃ Θ, bigJFixed_curve_recovery P.theory T₀ φY Θ) ∧
      ∀ μ : P.CurveModel, ∃ V, bigJFixed_section_loops
        (groupSchemeActionProjectionPseudofunctor Tr Q) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) actY ((actFst (G := Tr) Q.toBase).vcomp (schemeStackMap tY)) g P V ∧
      ∀ ω, V ω →
      ∃ d w, bigJFixed_cartesian_orbit hQ (complexDual K) pt hW act α g P μ ω _ d w (Iso.refl _))
    -- the lines
    (Lψ : Fin (m+1) → StackFiniteLocallyFreeModule M(F,m+1,d).X)
    (hψ : ∀ j, Nonempty (stackFiniteLocallyFree_toEtale (Lψ j) ≅ stableMapPsiPowerCotangentModule F (m+1) d
        (stableMapDMRealization_dm F (m+1) d).1
        (chosenStableMapMarkedCotangentPresentation F (m+1) d (stableMapDMRealization_dm F (m+1) d).1) j))
    (hψ₁ : ∀ l x t, ((Lψ l).pullback x).rank t = 1)
    (CL : Fin (m+1) → StackFiniteLocallyFreeModule (OnBase X).X)
    (BL : ∀ j, Fin (cnt(σ,u,j)+1) → StackFiniteLocallyFreeModule (OnBase X).X)
    (hB : ∀ j l x t, ((BL j l).pullback x).rank t = 1)
    (wt : ∀ j, Fin (cnt(σ,u,j)+1) → Fin 1 →₀ ℤ)
    (lines : ∀ {Q : StackOver base} (ι : StackOver.Hom Q (OnBase X)) l,
      Nonempty ((stackFiniteLocallyFree_pullback ι.left (CL l)).carrier ≅
        (stackFiniteLocallyFree_pullback (atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)).left (Lψ l)).carrier))
    -- the arms at every test stack
    (ra : Fin (n+1) → (Fin 1 →₀ ℤ) → ℤ)
    (RA : ∀ {Q : StackOver base} (_ : IsSeparatedDMFiniteType Q) (_ : StackOver.Hom Q (OnBase X)),
      Fin (n+1) → (Fin 1 →₀ ℤ) → D[Q.X])
    (arms : ∀ (j : Fin (n+1)) {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (_ : GeometricPoint Q.X)
      (O : RelativeDmCotangentPresentation Q.toBase) (ι : StackOver.Hom Q (OnBase X))
      (u₀ : St Q.X ⟶ St Wq(Q))
      (_ : u₀.vcomp (actFst (G := Tr) Q.toBase) = Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tr)).left))
      (_ : u₀.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) = Pseudofunctor.StrongTrans.id (St Q.X))
      (sQ : St Q.X ⟶ St Wq(Q))
      (_ : sQ.vcomp (actFst (G := Tr) Q.toBase) = Q.toBase.vcomp (schemeStackMap z₀.left))
      (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) = Pseudofunctor.StrongTrans.id (St Q.X)),
      ∃ (B : D[Q.X]) (s : B ⟶ B)
        (b : ∀ l (t : I(Q,Y)),
          Cell(Q.X,schemeStack Y.scheme;(atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)).left.vcomp ev(Y,cnt(σ,u,j)+1,β j,𝟙 Y.over,l),t) →
          (B ⟶ tg(Y,hQ,complexDual K,t)))
        (Ar : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)
        (y : Ar.P ⟶ Ar.P),
      (∃ (P : PrestableTheory Y (cnt(σ,u,j)+1) (β j)) (μ : P.CurveModel)
        (V : Cell(Q.X,P.B;(atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)).left.vcomp P.p,(atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)).left.vcomp P.p) → Prop)
        (ω : Cell(Q.X,P.B;(atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)).left.vcomp P.p,(atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)).left.vcomp P.p)),
        bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) actY ((actFst (G := Tr) Q.toBase).vcomp (schemeStackMap tY)) (atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)) P V ∧ V ω ∧
        (∀ l, BigJFixedSurvivor ((atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)).left.vcomp P.p) ω μ.b l
          (stackFiniteLocallyFree_pullback ι.left (BL j l)) (mon(Q,z₀,wt j l))) ∧
        ∃ ew, bigJFixed_cartesian_orbit hQ (complexDual K) pt hW act α (atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)) P μ ω B s b ew ∧
          bigJFixed_based_model hQ T₀ φY P (atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)) ew ω Ar.t Ar.l Ar.ψ O Ar.p Ar.m) ∧
      Triangle.mk Ar.p Ar.t Ar.m ∈ distTriang D[Q.X] ∧
      (Ar.t ≫ y = Ar.l ≫ Ar.t ∧ y ≫ Ar.m = Ar.m) ∧
      PerfectAmplitudeComplex Q.X hQ.1 Ar.P ∧
      ∀ i : Fin 1 →₀ ℤ, ∃ (E Ya Fi : D[Q.X]) (Rb : Retract Fi B) (Ta : Retract Ya Ar.P),
        bigJFixed_spectral_retract (s - (derivedUnitAction (Z := Q.X)
          (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) (B))) Rb ∧
        bigJFixed_spectral_retract ((fun v : Ar.P ⟶ Ar.P => v ≫ v)^[2] (y - (derivedUnitAction (Z := Q.X)
          (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) (Ar.P)))) Ta ∧
        (∃ (a : E ⟶ complexDual Fi) (δ : Ya ⟶ E⟦(1 : ℤ)⟧),
          Triangle.mk a (complexDualMap Rb.r ≫ (Ar.ψ ≫ Ar.t) ≫ Ta.r) δ ∈ distTriang D[Q.X]) ∧
        Nonempty (E ≅ RA hQ ι j i) ∧
        ∀ y : GeometricPoint Q.X, Rk(hQ.1,y,Ya) = ra j i)
    -- the centre at every test stack
    (TC : ∀ {Q : StackOver base} (_ : IsSeparatedDMFiniteType Q) (_ : StackOver.Hom Q (OnBase X)),
      (Fin 1 →₀ ℤ) → D[Q.X])
    (centre : ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (ι : StackOver.Hom Q (OnBase X)),
      ∃ (B : D[Q.X]) (s : B ⟶ B),
      (∃ b, bigJFixed_centre_orbit hQ (complexDual K) pt hW act α f (atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)) B s b) ∧
      ∀ i : Fin 1 →₀ ℤ, i ≠ 0 → ∃ (E : D[Q.X]) (R : Retract E B),
        bigJFixed_spectral_retract (s - (derivedUnitAction (Z := Q.X)
          (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) (B))) R ∧ Nonempty (complexDual E ≅ TC hQ ι i))
    -- the nodes at every test stack
    (NL : ∀ {Q : StackOver base} (_ : StackOver.Hom Q (OnBase X)),
      Fin (n+1) → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule Q.X)
    (nodes : ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (ι : StackOver.Hom Q (OnBase X)),
      ∃ (t : Fin (n+1) → I(Q,Y))
      (_ : ∀ j, Cell(Q.X,schemeStack Y.scheme;(atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)).left.vcomp ev(F,m+1,d,f,(u j).castSucc),t j))
      (_ : ∀ j, Cell(Q.X,schemeStack Y.scheme;
        (atQ(ι,real(X,Y,cnt(σ,u,j)+1,β j,q j)) : StackOver.Hom Q M(Y,cnt(σ,u,j)+1,β j)).left.vcomp ev(Y,cnt(σ,u,j)+1,β j,𝟙 Y.over,Fin.last cnt(σ,u,j)),t j))
      (e : ∀ j, tg(Y,hQ,complexDual K,t j) ⟶ tg(Y,hQ,complexDual K,t j)),
      (∀ j, bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
        (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α (t j) (e j)) ∧
      ∀ i : Fin 1 →₀ ℤ, i ≠ 0 → ∀ j, ∃ (E : D[Q.X]) (R : Retract E tg(Y,hQ,complexDual K,t j)),
        bigJFixed_spectral_retract (e j - (derivedUnitAction (Z := Q.X)
          (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) (tg(Y,hQ,complexDual K,t j)))) R ∧
        ∃ M : Mod[Q.X], Vec[Q.X] M ∧ Nonempty (EtaleOf (NL ι j i) ≅ M.dual) ∧
          Nonempty (complexDual E ≅ (singleFunctor Mod[Q.X] 0).obj M))
    -- the total at every test stack
    (P : PrestableTheory Y (h₀+1) total) (μ : P.CurveModel) {A : StackOver base}
    (i₀ : StackInGroupoids.Hom A.X M(Y,h₀+1,total).X) (rt : (Fin 1 →₀ ℤ) → ℤ)
    (hit miss : ∀ {Q : StackOver base} (_ : IsSeparatedDMFiniteType Q) (_ : StackOver.Hom Q A),
      (Fin 1 →₀ ℤ) → D[Q.X] → Prop)
    (whole : ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (_ : GeometricPoint Q.X)
      (O : RelativeDmCotangentPresentation Q.toBase) (ι : StackOver.Hom Q (OnBase X)) (w : StackOver.Hom Q A)
      (_ : Cell(Q.X,M(Y,h₀+1,total).X;w.left.vcomp i₀,(atQ(ι,real(X,Y,h₀+1,total,gl)) : StackOver.Hom Q M(Y,h₀+1,total)).left))
      (u₀ : St Q.X ⟶ St Wq(Q))
      (_ : u₀.vcomp (actFst (G := Tr) Q.toBase) = Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tr)).left))
      (_ : u₀.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) = Pseudofunctor.StrongTrans.id (St Q.X))
      (sQ : St Q.X ⟶ St Wq(Q))
      (_ : sQ.vcomp (actFst (G := Tr) Q.toBase) = Q.toBase.vcomp (schemeStackMap z₀.left))
      (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) = Pseudofunctor.StrongTrans.id (St Q.X)),
      ∃ V₀, bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) actY ((actFst (G := Tr) Q.toBase).vcomp (schemeStackMap tY)) (atQ(ι,real(X,Y,h₀+1,total,gl)) : StackOver.Hom Q M(Y,h₀+1,total)) P V₀ ∧
      ∃ v, V₀ v ∧
      ∃ (B : D[Q.X]) (s : B ⟶ B)
        (b : ∀ l (t : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;(atQ(ι,real(X,Y,h₀+1,total,gl)) : StackOver.Hom Q M(Y,h₀+1,total)).left.vcomp ev(Y,h₀+1,total,𝟙 Y.over,l),t) →
          (B ⟶ tg(Y,hQ,complexDual K,t)))
        (Ft : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)
        (y : Ft.P ⟶ Ft.P) (Vx : D[Q.X]) (dx : Vx ⟶ Vx) (Θ : Vx ≅ complexDual B),
      (∃ ew, bigJFixed_cartesian_orbit hQ (complexDual K) pt hW act α (atQ(ι,real(X,Y,h₀+1,total,gl)) : StackOver.Hom Q M(Y,h₀+1,total)) P μ v B s b ew ∧
        bigJFixed_based_model hQ T₀ φY P (atQ(ι,real(X,Y,h₀+1,total,gl)) : StackOver.Hom Q M(Y,h₀+1,total)) ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m) ∧
      dx ≫ Θ.hom = Θ.hom ≫ complexDualMap s ∧
      Triangle.mk Ft.p Ft.t Ft.m ∈ distTriang D[Q.X] ∧
      (Ft.t ≫ y = Ft.l ≫ Ft.t ∧ y ≫ Ft.m = Ft.m) ∧
      PerfectAmplitudeComplex Q.X hQ.1 Ft.P ∧
      (∃ K : (etaleLocallyPerfect Q.X.toSchPseudofunctor).FullSubcategory,
        Nonempty (B ≅ (etaleDerivedModuleEquivalence Q.X hQ.1).functor.obj K.obj.obj)) ∧
      ∀ i : Fin 1 →₀ ℤ, ∃ (A₁ R₀ Xi Ui : D[Q.X]) (Pr : Retract R₀ Vx) (Pt : Retract Xi Ft.P) (M : Retract Ui B),
        bigJFixed_spectral_retract (dx - (derivedUnitAction (Z := Q.X)
          (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) (Vx))) Pr ∧
        bigJFixed_spectral_retract (s - (derivedUnitAction (Z := Q.X)
          (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) (B))) M ∧
        bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (y - (derivedUnitAction (Z := Q.X)
          (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) (Ft.P)))) Pt ∧
        Θ.hom ≫ (Ft.ψ ≫ Ft.t) ≫ Pt.r ≫ Pt.i = Pr.r ≫ Pr.i ≫ Θ.hom ≫ (Ft.ψ ≫ Ft.t) ∧
        (∃ (l : A₁ ⟶ R₀) (δ : Xi ⟶ A₁⟦(1 : ℤ)⟧),
          Triangle.mk l (Pr.i ≫ Θ.hom ≫ (Ft.ψ ≫ Ft.t) ≫ Pt.r) δ ∈ distTriang D[Q.X]) ∧
        (∃ (a : A₁ ⟶ complexDual Ui) (δ : Xi ⟶ A₁⟦(1 : ℤ)⟧),
          Triangle.mk a (complexDualMap M.r ≫ (Ft.ψ ≫ Ft.t) ≫ Pt.r) δ ∈ distTriang D[Q.X]) ∧
        hit hQ w i A₁ ∧ miss hQ w i A₁ ∧
        ∀ y : GeometricPoint Q.X, Rk(hQ.1,y,Xi) = rt i)

include hK hz glued degree free fix test hψ hψ₁ hB arms centre nodes whole in
/-- **The rank formula of an ordered gluing at a nonzero character.** The ranks of the domain weights
of the arms and of the total do not depend on the test stack, so the formula follows from the
ordered comparison at one complex point of the gluing. -/
theorem bigJFixed_series_test_rank {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (gp : GeometricPoint Q.X) (ι : StackOver.Hom Q (OnBase X)) (w : StackOver.Hom Q A)
    (c : Cell(Q.X,M(Y,h₀+1,total).X;w.left.vcomp i₀,(atQ(ι,real(X,Y,h₀+1,total,gl)) : StackOver.Hom Q M(Y,h₀+1,total)).left))
    (i : Fin 1 →₀ ℤ) (hi : i ≠ 0) (X' : D[Q.X]) (Ya' : Fin (n+1) → D[Q.X])
    (hY' : ∀ j, PerfectAmplitudeComplex Q.X hQ.1 (Ya' j)) (y' : GeometricPoint Q.X)
    (hX' : Rk(hQ.1,y',X') = rt i) (hYr : ∀ j, Rk(hQ.1,y',(Ya' j)) = ra j i) :
    Rk(hQ.1,y',X') =
      ((List.ofFn fun j : Fin (n+1) => (((singleFunctor Mod[Q.X] 0).obj
        (if i = wt (Fin.revPerm j) (Fin.last cnt(σ,u,(Fin.revPerm j))) then
          EtaleOf (stackFiniteLocallyFree_pullback (atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)).left (Lψ (u (Fin.revPerm j)).castSucc)) ⊗
          EtaleOf (stackFiniteLocallyFree_pullback ι.left (BL (Fin.revPerm j) (Fin.last cnt(σ,u,(Fin.revPerm j)))))
          else 0))⟦(1 : ℤ)⟧ : D[Q.X])).reverse.map (bigJFixed_point_rank hQ.1 y')).sum +
        Rk(hQ.1,y',(⨁ (Fin.cons (α := fun _ => D[Q.X]) 0 (fun j => Ya' (Fin.revPerm j))))) := by
  obtain ⟨hQp,⟨gpp⟩,hzero,maps⟩ := bigJFixed_series_point_test
  obtain ⟨p₀⟩ := maps Q hQ gp
  obtain ⟨u₀,hu',hu⟩ := bigJFixed_point_section (⟨schemeStack base,schemeStackMap (𝟙 base)⟩ : StackOver base) Tr
    (MonObj.one (X := Tr))
  obtain ⟨sQ,hq,hs⟩ := bigJFixed_point_section (⟨schemeStack base,schemeStackMap (𝟙 base)⟩ : StackOver base) Tr z₀
  obtain ⟨O⟩ := nonempty_relativeDmCotangentPresentation
    (⟨schemeStack base,schemeStackMap (𝟙 base)⟩ : StackOver base) hQp.1
  choose BA dA bA Ar vi armIn triA lawA perfA wtA using fun j => arms j hQp gpp O atQ(p₀,ι) u₀ hu hu' sQ hs hq
  obtain ⟨B₀,d₀,⟨b₀,ho⟩,-⟩ := centre hQp atQ(p₀,ι)
  obtain ⟨t,L,R,e,hop,-⟩ := nodes hQp atQ(p₀,ι)
  obtain ⟨V₀,hV,v,hv,Bt,xt,wt',Ft,y,Vx,dx,Θ,⟨ew,orb,mod⟩,-,-,hy,hP,perf,wtT⟩ := whole hQp gpp O atQ(p₀,ι)
    atQ(p₀,w) (Bicategory.associator (B := SchPseudofunctor.{0}) p₀.left w.left i₀ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p₀.left c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) p₀.left ι.left (Over.Hom.left real(X,Y,h₀+1,total,gl))).symm) u₀ hu hu' sQ hs hq
  obtain ⟨A₁,R₀,Xi,Ui,Pr,Pt,M,-,-,hPt,-,-,-,-,-,rkT⟩ := wtT i
  choose Ea Ya Fi Rb Ta hRb hTa hEa hRarm rkY using fun j => wtA j i
  exact bigJFixed_series_ordered_formula hQp _ u₀ hu hu' _ T₀ φY hK O z₀ hz pt hW act α f u σ d β total X p q
    gl tag lift glued degree atQ(p₀,ι) free fix (hzero O hQp.1 _)
    (fun {r Δ₁} g => test hQp gpp u₀ hu hu' sQ hs hq g) B₀ BA d₀ dA b₀ bA
    (fun l => stackFiniteLocallyFree_pullback _ (Lψ l))
    (fun j l => stackFiniteLocallyFree_pullback _ (BL j l)) _ Ar (fun j => wt j (Fin.last _)) ho
    ⟨Lψ,hψ,fun _ => rfl⟩ armIn (fun _ => rfl)
    (fun l => stackFiniteLocallyFree_pullback_rank _ _ 1 (hψ₁ l))
    (fun j l => stackFiniteLocallyFree_pullback_rank _ _ 1 (hB j l))
    P μ hV v hv Bt xt wt' Ft ew orb mod y hy.1 hP perf t L R e hop triA vi (fun j => (lawA j).1)
    (fun j => (lawA j).2) perfA i hi Ta hTa Pt hPt hQ
    (fun l => stackFiniteLocallyFree_pullback (atQ(ι,real(X,F,m+1,d,p)) : StackOver.Hom Q M(F,m+1,d)).left (Lψ l))
    (fun j l => stackFiniteLocallyFree_pullback ι.left (BL j l))
    (fun l => stackFiniteLocallyFree_pullback_rank _ _ 1 (hψ₁ l))
    (fun j l => stackFiniteLocallyFree_pullback_rank _ _ 1 (hB j l))
    gpp y' X' Ya' hY' (hX'.trans (rkT gpp).symm) (fun j => (hYr j).trans (rkY j gpp).symm)

include hK hz glued degree free fix test hψ hψ₁ hB arms centre nodes whole lines in
/-- **An ordered gluing at a test stack.** If the arms, the centre, the nodes and the total give their
based pieces and weights at every test stack, then at every test stack the marks survive on the glued
curve at one section loop, and at every nonzero character the weights fit in the moving diagram. -/
theorem bigJFixed_series_close {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (gp : GeometricPoint Q.X) (ι : StackOver.Hom Q (OnBase X)) (w : StackOver.Hom Q A)
    (c : Cell(Q.X,M(Y,h₀+1,total).X;w.left.vcomp i₀,(atQ(ι,real(X,Y,h₀+1,total,gl)) : StackOver.Hom Q M(Y,h₀+1,total)).left))
    (u₀ : St Q.X ⟶ St Wq(Q))
      (_ : u₀.vcomp (actFst (G := Tr) Q.toBase) = Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tr)).left))
      (_ : u₀.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) = Pseudofunctor.StrongTrans.id (St Q.X))
      (sQ : St Q.X ⟶ St Wq(Q))
      (_ : sQ.vcomp (actFst (G := Tr) Q.toBase) = Q.toBase.vcomp (schemeStackMap z₀.left))
      (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) = Pseudofunctor.StrongTrans.id (St Q.X)) :
    let C := fun l => stackFiniteLocallyFree_pullback ι.left (CL l)
    let EA := fun j l => stackFiniteLocallyFree_pullback ι.left (BL j l)
    let Sm := fun j i => if i = wt j (Fin.last cnt(σ,u,j)) then stackFiniteLocallyFree_dual
      (stackFiniteLocallyFree_tensor (C (u j).castSucc) (EA j (Fin.last cnt(σ,u,j)))) else
        stackFiniteLocallyFree_zero Q.X
    (∀ i : Fin 1 →₀ ℤ, i ≠ 0 →
      ∃ A₀ A₁ : D[Q.X], hit hQ w i A₀ ∧ miss hQ w i A₀ ∧
        Nonempty (A₁ ≅ ⨁ (Fin.cons (α := fun _ => D[Q.X]) (TC hQ ι i) (fun j => RA hQ ι j i))) ∧
        ∃ (NT : D[Q.X]) (WN : Fin (n+1) → D[Q.X])
          (P R₀ : Fin (n+1) → Mod[Q.X]) (V W X Y : D[Q.X])
          (n : NT ⟶ V) (a : V ⟶ W) (δ : W ⟶ NT⟦(1 : ℤ)⟧)
          (l : A₀ ⟶ W) (t : W ⟶ X) (u : X ⟶ A₀⟦(1 : ℤ)⟧)
          (j : A₁ ⟶ V) (b : V ⟶ Y) (v : Y ⟶ A₁⟦(1 : ℤ)⟧) (d : X ⟶ Y),
          Triangle.mk n a δ ∈ distTriang (D[Q.X]) ∧
          Triangle.mk l t u ∈ distTriang (D[Q.X]) ∧
          Triangle.mk j b v ∈ distTriang (D[Q.X]) ∧
          TrianglePath ((List.ofFn fun k => (DerivedCategory.singleFunctor Mod[Q.X] 0).obj (R₀ k)).map
            fun O => O⟦(1 : ℤ)⟧) d ∧ a ≫ t ≫ d = b ∧
          Nonempty (NT ≅ ⨁ WN) ∧
          (∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor Mod[Q.X] 0).obj (P j))) ∧
          (∀ j, Vec[Q.X] (P j)) ∧ (∀ j, Vec[Q.X] (R₀ j)) ∧
          (∀ j, Nonempty (EtaleOf (NL ι j i) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (Sm j i) ≅ (R₀ j).dual))) ∧
    ∃ V₀, bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) actY ((actFst (G := Tr) Q.toBase).vcomp (schemeStackMap tY)) (atQ(ι,real(X,Y,h₀+1,total,gl)) : StackOver.Hom Q M(Y,h₀+1,total)) P V₀ ∧
    ∃ v, V₀ v ∧
    let N := Fin.cons (α := fun _ : Fin ((n+1)+1) => ℕ) (m+1) (fun j => cnt(σ,u,j) + 1)
    let L := Fin.cons (α := fun i => Fin (N i) → StackFiniteLocallyFreeModule Q.X) C EA
    let r := Fin.cons (α := fun i => Fin (N i) → ∀ R : CommRingCat.{0},
      (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤)) (fun _ _ _ => 1) (fun j l => mon(Q,z₀,wt j l))
    ∃ (part : Fin (h₀+1) → Fin ((n+1)+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h₀) = ⟨0,Fin.last m⟩ ∧
    (∀ a : Fin h₀, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin cnt(σ,u,j)),
      code ((Finset.univ.filter fun a => σ a = u j).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    ∀ j, BigJFixedSurvivor ((atQ(ι,real(X,Y,h₀+1,total,gl)) : StackOver.Hom Q M(Y,h₀+1,total)).left.vcomp P.p) v μ.b j (L (part j) (lab j)) (r (part j) (lab j)) := by
  intro C EA Sm
  obtain ⟨O⟩ := nonempty_relativeDmCotangentPresentation Q hQ.1
  choose BA dA bA Ar vi armIn triA lawA perfA wtA using fun j => arms j hQ gp O ι u₀ ‹_› ‹_› sQ ‹_› hq
  obtain ⟨B₀,d₀,⟨b₀,ho⟩,wtC⟩ := centre hQ ι
  obtain ⟨t,L,R,e,hop,wtN⟩ := nodes hQ ι
  obtain ⟨V₀,hV,v,hv,Bt,xt,wt',Ft,y,Vx,dx,Θ,⟨ew,orb,mod⟩,hΘ,-,hy,hP,perf,wtT⟩ := whole hQ gp O ι w c u₀ ‹_› ‹_› sQ ‹_› hq
  obtain ⟨part,lab,l₁,l₂,l₃,out⟩ := bigJFixed_series_ordered hQ _ u₀ ‹_› ‹_› _ T₀ φY hK O z₀ hz pt hW act α
    f u σ d β total X p q gl tag lift glued degree ι free fix
    (fun {r Δ₁} g => test hQ gp u₀ ‹_› ‹_› sQ ‹_› hq g) B₀ BA d₀ dA b₀ bA
    (fun l => stackFiniteLocallyFree_pullback _ (Lψ l))
    (fun j l => stackFiniteLocallyFree_pullback ι.left (BL j l)) _ Ar (fun j => wt j (Fin.last _)) ho
    ⟨Lψ,hψ,fun _ => rfl⟩ armIn (fun _ => rfl)
    (fun l => stackFiniteLocallyFree_pullback_rank _ _ 1 (hψ₁ l))
    (fun j l => stackFiniteLocallyFree_pullback_rank _ _ 1 (hB j l)) C (lines ι)
  obtain ⟨surv,diag⟩ := out P μ hV v hv
  refine ⟨fun i hi => ?_,V₀,hV,v,hv,part,lab,l₁,l₂,l₃,surv⟩
  obtain ⟨A₁,R₀,Xi,Ui,Pr,Pt,M,p₁,-,p₃,p₄,⟨l,δ,t₁⟩,-,h₁,h₂,rkT⟩ := wtT i
  obtain ⟨Fc,R₁,hR₁,hT⟩ := wtC i hi
  choose Ea Ya Fi Rb Ta hRb hTa hEa hRarm rkY using fun j => wtA j i
  choose Nd Tn hTn Pn hPn hN hdN using wtN i hi
  exact diag Bt xt wt' Ft ew orb mod y hy.1 hP perf t L R e hop triA vi (fun j => (lawA j).1)
    (fun j => (lawA j).2) perfA i hi R₁ hR₁ Rb hRb Tn hTn (fun j => NL ι j i) Pn hPn hN hdN Ta hTa hEa Pt p₃
    (fun y' => bigJFixed_series_test_rank tY T₀ φY hK z₀ hz pt hW act α f u σ d β total X p q gl tag lift glued degree
      free fix test Lψ hψ hψ₁ BL hB wt ra RA arms TC centre NL nodes P μ i₀ rt hit miss whole hQ gp ι w c i hi Xi Ya
      (fun j => perfectAmplitudeComplex_of_retract (Ta j) (perfA j)) y' (rkT y') (fun j => rkY j y')) Θ Pr dx p₁ hΘ p₄ t₁
    (hit hQ w i) (miss hQ w i) h₁ h₂ (TC hQ ι i) (fun j => RA hQ ι j i) hT hRarm

end HodgeAtoms.Stack
