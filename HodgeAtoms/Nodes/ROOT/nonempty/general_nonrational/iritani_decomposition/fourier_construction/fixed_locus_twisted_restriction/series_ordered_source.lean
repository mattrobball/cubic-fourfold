module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_formula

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

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y : SmoothProjectiveComplexVariety} {K : D[schemeStack Y.scheme]}
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St Wq(Q) ⟶ St (schemeStack L₀.left)) (w₀ : St Q.X ⟶ St Wq(Q))
    (hw : w₀.vcomp (actFst (G := Tr) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tr)).left))
    (hw' : w₀.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) =
      Pseudofunctor.StrongTrans.id (St Q.X))
    {s₀ : St Q.X ⟶ St Wq(Q)} (us : s₀ ≫ groupSchemeActionProjectionPseudofunctor Tr Q ≅ 𝟙 (St Q.X))
    (T₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (φY : K ≅ T₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hK : IsBundleComplex K) (O : RelativeDmCotangentPresentation Q.toBase)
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
    (ι : StackOver.Hom Q (OnBase X))
    (free : ∀ i, i ∉ Set.range u → (Finset.univ.filter fun a => σ a = i).card = 1)
    (fix : ∀ (V : Scheme.{0}) (y : (St GP(L₀,Y)).obj ⟨op V⟩) (z : V ⟶ F.scheme),
      y.snd.down.as = z ≫ f.left →
        (((actY.smul.app ⟨op V⟩).toFunctor).obj y).down.as = y.snd.down.as)

include hw hw' hK hz glued degree free fix in
seal unboundedTotalDirectImage dmStackDerivedPullback in
set_option cleanup.letToHave false in
/-- **The rank formula for the ordered comparison at the trivial character.** Take the inputs of
the ordered comparison of a series of arms, in the original order of the arms, over a test stack
whose cotangent object over the base is zero, with a total piece, node actions and the weights of
the arms and of the total at the trivial character. Then on any second test stack with rank one
lines, the rank of a complex that has the rank of the total weight is the sum of the ranks of the
attaching lines and of complexes that have the ranks of the domain of the first piece and of the
arm weights. -/
theorem bigJFixed_series_ordered_source
    (hH : IsZero (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack)) :
    let Z := complexDual K
    ∀ (_ : ∀ {k : ℕ} {δ₁ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,δ₁)),
      ∃ P : PrestableTheory Y k δ₁, (∃ Θ, bigJFixed_curve_recovery P.theory T₀ φY Θ) ∧
      ∀ μ : P.CurveModel, ∃ V, bigJFixed_section_loops
        (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V ∧
      ∀ ω, V ω →
      ∃ d w, bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ ω _ d w (Iso.refl _)),
    let k := fun j => (Finset.univ.filter fun a => σ a = u j).card
    let xF : StackOver.Hom Q M(F,m+1,d) := atQ(ι,real(X,F,m+1,d,p))
    let xA : ∀ j, StackOver.Hom Q M(Y,k j+1,β j) := fun j => atQ(ι,real(X,Y,k j+1,β j,q j))
    let g : StackOver.Hom Q M(Y,h₀+1,total) := atQ(ι,real(X,Y,h₀+1,total,gl))
    ∀ (B₀ : D[Q.X]) (BA : Fin (n+1) → D[Q.X]) (d₀ : B₀ ⟶ B₀) (dA : ∀ j, BA j ⟶ BA j)
      (b₀ : ∀ l (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,f,l),s) →
        (B₀ ⟶ tg(Y,hQ,Z,s)))
      (bA : ∀ j l (s : I(Q,Y)),
        Cell(Q.X,schemeStack Y.scheme;(xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,l),s) →
        (BA j ⟶ tg(Y,hQ,Z,s)))
      (E₀ : Fin (m+1) → StackFiniteLocallyFreeModule Q.X)
      (EA : ∀ j, Fin (k j+1) → StackFiniteLocallyFreeModule Q.X)
      (rA : ∀ j, Fin (k j+1) → ∀ R : CommRingCat.{0}, (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
      (Ar : ∀ j, BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (BA j))
      (κ : Fin (n+1) → Fin 1 →₀ ℤ),
    bigJFixed_centre_orbit hQ Z pt hW act α f xF B₀ d₀ b₀ →
    (∃ L : Fin (m+1) → StackFiniteLocallyFreeModule M(F,m+1,d).X,
      (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (L j) ≅ stableMapPsiPowerCotangentModule F (m+1) d
        (stableMapDMRealization_dm F (m+1) d).1
        (chosenStableMapMarkedCotangentPresentation F (m+1) d (stableMapDMRealization_dm F (m+1) d).1) j)) ∧
      (∀ j, E₀ j = stackFiniteLocallyFree_pullback xF.left (L j))) →
    (∀ j : Fin (n+1), ∃ (P : PrestableTheory Y (k j+1) (β j)) (μ : P.CurveModel)
      (V : Cell(Q.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p) → Prop)
      (ω : Cell(Q.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p)),
      bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ (xA j) P V ∧ V ω ∧
      (∀ l, BigJFixedSurvivor ((xA j).left.vcomp P.p) ω μ.b l (EA j l) (rA j l)) ∧
      ∃ ew, bigJFixed_cartesian_orbit hQ Z pt hW act α (xA j) P μ ω (BA j) (dA j) (bA j) ew ∧
        bigJFixed_based_model hQ T₀ φY P (xA j) ew ω (Ar j).t (Ar j).l (Ar j).ψ O (Ar j).p (Ar j).m) →
    (∀ j, rA j (Fin.last (k j)) = fun R a =>
      (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap z₀.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj a).down.as.op) (splitTorusMonomial base (κ j))) →
    (∀ l x t, ((E₀ l).pullback x).rank t = 1) →
    (∀ j l x t, ((EA j l).pullback x).rank t = 1) →
    let Tg := fun s : I(Q,Y) => tg(Y,hQ,Z,s)
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) ι) X
    ∀ (P : PrestableTheory Y (h₀+1) total) (μ : P.CurveModel) {V₀},
      bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V₀ →
      ∀ v, V₀ v →
    ∀ (A : D[Q.X]) (x : A ⟶ A)
    (w : ∀ i (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,h₀+1,total,𝟙 Y.over,i),s) →
      (A ⟶ Tg s))
    (Ft : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) A) (ew : _)
    (_ : bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ v A x w ew)
    (_ : bigJFixed_based_model hQ T₀ φY P g ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m)
    (y : Ft.P ⟶ Ft.P) (_ : Ft.t ≫ y = Ft.l ≫ Ft.t)
    (_ : PerfectAmplitudeComplex Q.X hQ.1 Ft.P)
    (_ : ∃ K : (etaleLocallyPerfect Q.X.toSchPseudofunctor).FullSubcategory,
      Nonempty (A ≅ (etaleDerivedModuleEquivalence Q.X hQ.1).functor.obj K.obj.obj))
    (t : Fin (n+1) → I(Q,Y))
    (_ : ∀ j, Cell(Q.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,f,(u j).castSucc),t j))
    (_ : ∀ j, Cell(Q.X,schemeStack Y.scheme;
      (xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,Fin.last (k j)),t j))
    (e : ∀ j, Tg (t j) ⟶ Tg (t j))
    (_ : ∀ j, bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) Z α (t j) (e j))
    (_ : ∀ j, Triangle.mk (Ar j).p (Ar j).t (Ar j).m ∈ distTriang D[Q.X])
    (vi : ∀ j, (Ar j).P ⟶ (Ar j).P) (_ : ∀ j, (Ar j).t ≫ vi j = (Ar j).l ≫ (Ar j).t)
    (_ : ∀ j, vi j ≫ (Ar j).m = (Ar j).m)
    (_ : ∀ j, PerfectAmplitudeComplex Q.X hQ.1 (Ar j).P)
    {Ya : Fin (n+1) → D[Q.X]} (Ta : ∀ j, Retract (Ya j) (Ar j).P)
    (_ : ∀ j, bigJFixed_spectral_retract ((fun v : (Ar j).P ⟶ (Ar j).P => v ≫ v)^[2]
      (vi j - sI 0 (Ar j).P)) (Ta j))
    {X : D[Q.X]} (Pt : Retract X Ft.P)
    (_ : bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (y - sI 0 Ft.P)) Pt)
    {Q' : StackOver base} (hQ' : IsSeparatedDMFiniteType Q')
    (C' : Fin (m+1) → StackFiniteLocallyFreeModule Q'.X)
    (EA' : ∀ j, Fin (k j+1) → StackFiniteLocallyFreeModule Q'.X)
    (_ : ∀ l x t, ((C' l).pullback x).rank t = 1)
    (_ : ∀ j l x t, ((EA' j l).pullback x).rank t = 1)
    (y₀ : GeometricPoint Q.X) (y' : GeometricPoint Q'.X) (X' : D[Q'.X])
    (Y0' : D[Q'.X]) (Ya' : Fin (n+1) → D[Q'.X])
    (_ : PerfectAmplitudeComplex Q'.X hQ'.1 Y0')
    (_ : ∀ j, PerfectAmplitudeComplex Q'.X hQ'.1 (Ya' j))
    (_ : Rk(hQ'.1,y',X') = Rk(hQ.1,y₀,X))
    (_ : ∀ C : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B₀,
      bigJFixed_series_origin hQ T₀ φY f xF b₀ O C → Rk(hQ'.1,y',Y0') = Rk(hQ.1,y₀,C.P))
    (_ : ∀ j, Rk(hQ'.1,y',(Ya' j)) = Rk(hQ.1,y₀,(Ya j))),
    Rk(hQ'.1,y',X') =
      ((List.ofFn fun j : Fin (n+1) => ((singleFunctor Mod[Q'.X] 0).obj
        (if (0 : Fin 1 →₀ ℤ) = κ (Fin.revPerm j) then EtaleOf (C' (u (Fin.revPerm j)).castSucc) ⊗
          EtaleOf (EA' (Fin.revPerm j) (Fin.last (k (Fin.revPerm j)))) else 0))⟦(1 : ℤ)⟧).reverse.map
        (bigJFixed_point_rank hQ'.1 y')).sum +
        Rk(hQ'.1,y',(⨁ (Fin.cons (α := fun _ => D[Q'.X]) Y0' (fun j => Ya' (Fin.revPerm j))))) := by
  intro Z test k xF xA g B₀ BA d₀ dA b₀ bA E₀ EA rA Ar κ ho hl ha hr hc hb Tg sI P μ V₀ hV v hv
  obtain ⟨part',lab',c₁,c₂,c₃,out⟩ := bigJFixed_series_apply hQ t₀ w₀ hw hw' us T₀ φY hK O z₀ hz pt hW act
    α f u σ d β total X p q gl tag lift glued degree ι free fix test B₀ BA d₀ dA b₀ bA E₀ EA rA Ar κ ho hl
    ha hr
  intro A x w Ft ew orb mod y hy hY perf t L' R' e act' tri vi hvi hvm hP Ya Ta hTa Xt Pt hPt
    Q' hQ' C' EA' hc' hb' y₀ y' X' Y0' Ya' hY0 hY' hx h0 hyy
  exact bigJFixed_source_formula hQ T₀ φY pt hW act α _ _ _ _ _ _ _ _ _ _ _ O _ g P μ v
    z₀ hH (fun j => E₀ (u j).castSucc) (fun j => EA j (Fin.last (k j)))
    (fun j => hc _) (fun j => hb j _) hQ'.1 (fun j => C' (u j).castSucc)
    (fun j => EA' j (Fin.last (k j))) (fun j => hc' _) (fun j => hb' j _) κ
    (out P μ hV v hv).2 A x w Ft ew orb mod y hy hY
    (fun j => t (Fin.revPerm j)) (fun j => L' (Fin.revPerm j)) (fun j => R' (Fin.revPerm j))
    (fun j => e (Fin.revPerm j)) (fun j => act' (Fin.revPerm j)) (fun j => tri (Fin.revPerm j))
    (fun j => vi (Fin.revPerm j)) (fun j => hvi (Fin.revPerm j)) (fun j => hP (Fin.revPerm j))
    (fun j => Ta (Fin.revPerm j)) (fun j => hTa (Fin.revPerm j)) Pt hPt y₀ y' X'
    (Fin.cons (α := fun _ => D[Q'.X]) Y0' (fun j => Ya' (Fin.revPerm j)))
    (Fin.cases hY0 (fun j => hY' (Fin.revPerm j))) hx h0 (fun j => hyy (Fin.revPerm j))

end HodgeAtoms.Stack
