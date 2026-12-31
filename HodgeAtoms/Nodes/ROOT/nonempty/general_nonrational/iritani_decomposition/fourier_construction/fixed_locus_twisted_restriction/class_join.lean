module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_rank_joined
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_zero
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract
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

include hK hz glued degree free fix in
seal unboundedTotalDirectImage dmStackDerivedPullback in
set_option cleanup.letToHave false in
/-- At the trivial character the ordered series and the normalization in the original arm
order use the same centre evaluation. The domain ranks add at every point, and the sum of
the arm complements supplies the complement of the direct sum of the spectral retracts. -/
theorem bigJFixed_class_join {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (ι : StackOver.Hom Q (OnBase X)) (κ : Fin (n+1) → Fin 1 →₀ ℤ) (rt0 : ℤ) (ra0 : Fin (n+1) → ℤ)
    (data : ∀ {Q0 : StackOver base} (hQ0 : IsSeparatedDMFiniteType Q0) (_ : GeometricPoint Q0.X)
      (p₀ : StackOver.Hom Q0 Q) (O : RelativeDmCotangentPresentation Q0.toBase)
      (u₀ : St Q0.X ⟶ St Wq(Q0))
      (_ : u₀.vcomp (actFst (G := Tr) Q0.toBase) = Q0.toBase.vcomp (schemeStackMap (MonObj.one (X := Tr)).left))
      (_ : u₀.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q0) = Pseudofunctor.StrongTrans.id (St Q0.X))
      (sQ : St Q0.X ⟶ St Wq(Q0))
      (_ : sQ.vcomp (actFst (G := Tr) Q0.toBase) = Q0.toBase.vcomp (schemeStackMap z₀.left))
      (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q0) = Pseudofunctor.StrongTrans.id (St Q0.X)),
      let Z := complexDual K
      let k := fun j => (Finset.univ.filter fun a => σ a = u j).card
      let xF : StackOver.Hom Q0 M(F,m+1,d) := atQ(atQ(p₀,ι),real(X,F,m+1,d,p))
      let xA : ∀ j, StackOver.Hom Q0 M(Y,k j+1,β j) := fun j => atQ(atQ(p₀,ι),real(X,Y,k j+1,β j,q j))
      let g : StackOver.Hom Q0 M(Y,h₀+1,total) := atQ(atQ(p₀,ι),real(X,Y,h₀+1,total,gl))
      let Tg := fun s : I(Q0,Y) => tg(Y,hQ0,Z,s)
      let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q0.X]) => derivedUnitAction (Z := Q0.X)
        (dmMonomialEndo (Q0.toBase.vcomp (schemeStackMap z₀.left)) ι) X
      (∀ {k : ℕ} {δ₁ : H₂(Y)} (g : StackOver.Hom Q0 M(Y,k,δ₁)),
        ∃ P : PrestableTheory Y k δ₁, (∃ Θ, bigJFixed_curve_recovery P.theory T₀ φY Θ) ∧
        ∀ μ : P.CurveModel, ∃ V, bigJFixed_section_loops
          (groupSchemeActionProjectionPseudofunctor Tr Q0) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) actY ((actFst (G := Tr) Q0.toBase).vcomp (schemeStackMap tY)) g P V ∧
        ∀ ω, V ω →
        ∃ d w, bigJFixed_cartesian_orbit hQ0 Z pt hW act α g P μ ω _ d w (Iso.refl _)) ∧
      ∃ (B₀ : D[Q0.X]) (BA : Fin (n+1) → D[Q0.X]) (d₀ : B₀ ⟶ B₀) (dA : ∀ j, BA j ⟶ BA j)
        (b₀ : ∀ l (s : I(Q0,Y)), Cell(Q0.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,f,l),s) →
          (B₀ ⟶ tg(Y,hQ0,Z,s)))
        (bA : ∀ j l (s : I(Q0,Y)),
          Cell(Q0.X,schemeStack Y.scheme;(xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,l),s) →
          (BA j ⟶ tg(Y,hQ0,Z,s)))
        (E₀ : Fin (m+1) → StackFiniteLocallyFreeModule Q0.X)
        (EA : ∀ j, Fin (k j+1) → StackFiniteLocallyFreeModule Q0.X)
        (rA : ∀ j, Fin (k j+1) → ∀ R : CommRingCat.{0}, (St Q0.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
        (Ar : ∀ j, BigJFixedBasedPiece (O.cotangentObject hQ0.1 (SDM base).isAlgebraicStack) (BA j)),
      bigJFixed_centre_orbit hQ0 Z pt hW act α f xF B₀ d₀ b₀ ∧
      (∃ L : Fin (m+1) → StackFiniteLocallyFreeModule M(F,m+1,d).X,
        (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (L j) ≅ stableMapPsiPowerCotangentModule F (m+1) d
          (stableMapDMRealization_dm F (m+1) d).1
          (chosenStableMapMarkedCotangentPresentation F (m+1) d (stableMapDMRealization_dm F (m+1) d).1) j)) ∧
        (∀ j, E₀ j = stackFiniteLocallyFree_pullback xF.left (L j))) ∧
      (∀ j : Fin (n+1), ∃ (P : PrestableTheory Y (k j+1) (β j)) (μ : P.CurveModel)
        (V : Cell(Q0.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p) → Prop)
        (ω : Cell(Q0.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p)),
        bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q0) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) actY ((actFst (G := Tr) Q0.toBase).vcomp (schemeStackMap tY)) (xA j) P V ∧ V ω ∧
        (∀ l, BigJFixedSurvivor ((xA j).left.vcomp P.p) ω μ.b l (EA j l) (rA j l)) ∧
        ∃ ew, bigJFixed_cartesian_orbit hQ0 Z pt hW act α (xA j) P μ ω (BA j) (dA j) (bA j) ew ∧
          bigJFixed_based_model hQ0 T₀ φY P (xA j) ew ω (Ar j).t (Ar j).l (Ar j).ψ O (Ar j).p (Ar j).m) ∧
      (∀ j, rA j (Fin.last (k j)) = fun R a =>
        (Scheme.Γ.map (((Q0.toBase.vcomp (schemeStackMap z₀.left)).app
          ⟨op (Spec R)⟩).toFunctor.obj a).down.as.op) (splitTorusMonomial base (κ j))) ∧
      (∀ l x t, ((E₀ l).pullback x).rank t = 1) ∧
      (∀ j l x t, ((EA j l).pullback x).rank t = 1) ∧
      ∃ (P : PrestableTheory Y (h₀+1) total) (μ : P.CurveModel)
        (V₀ : Cell(Q0.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p) → Prop),
        bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q0) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) actY ((actFst (G := Tr) Q0.toBase).vcomp (schemeStackMap tY)) g P V₀ ∧
      ∃ v, V₀ v ∧
      ∃ (A : D[Q0.X]) (x : A ⟶ A)
        (w : ∀ i (s : I(Q0,Y)), Cell(Q0.X,schemeStack Y.scheme;g.left.vcomp ev(Y,h₀+1,total,𝟙 Y.over,i),s) →
          (A ⟶ Tg s))
        (Ft : BigJFixedBasedPiece (O.cotangentObject hQ0.1 (SDM base).isAlgebraicStack) A) (ew : _),
      bigJFixed_cartesian_orbit hQ0 Z pt hW act α g P μ v A x w ew ∧
      bigJFixed_based_model hQ0 T₀ φY P g ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m ∧
      ∃ (y : Ft.P ⟶ Ft.P), Ft.t ≫ y = Ft.l ≫ Ft.t ∧
      PerfectAmplitudeComplex Q0.X hQ0.1 Ft.P ∧
      (∃ K : (etaleLocallyPerfect Q0.X.toSchPseudofunctor).FullSubcategory,
        Nonempty (A ≅ (etaleDerivedModuleEquivalence Q0.X hQ0.1).functor.obj K.obj.obj)) ∧
      ∃ (t : Fin (n+1) → I(Q0,Y))
        (_ : ∀ j, Cell(Q0.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,f,(u j).castSucc),t j))
        (_ : ∀ j, Cell(Q0.X,schemeStack Y.scheme;
          (xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,Fin.last (k j)),t j))
        (e : ∀ j, Tg (t j) ⟶ Tg (t j)),
      (∀ j, bigJFixed_node_action hQ0.1 (SDM Y.scheme) hW pr[J,Y] act
        (actFst (G := J) YS(Y).toBase) (Q0.toBase.vcomp (schemeStackMap pt.left)) Z α (t j) (e j)) ∧
      (∀ j, Triangle.mk (Ar j).p (Ar j).t (Ar j).m ∈ distTriang D[Q0.X]) ∧
      ∃ (vi : ∀ j, (Ar j).P ⟶ (Ar j).P), (∀ j, (Ar j).t ≫ vi j = (Ar j).l ≫ (Ar j).t) ∧
      (∀ j, vi j ≫ (Ar j).m = (Ar j).m) ∧
      (∀ j, PerfectAmplitudeComplex Q0.X hQ0.1 (Ar j).P) ∧
      ∃ (Ya : Fin (n+1) → D[Q0.X]) (Ta : ∀ j, Retract (Ya j) (Ar j).P),
      (∀ j, bigJFixed_spectral_retract ((fun v : (Ar j).P ⟶ (Ar j).P => v ≫ v)^[2]
        (vi j - sI 0 (Ar j).P)) (Ta j)) ∧
      ∃ (Xt : D[Q0.X]) (Pt : Retract Xt Ft.P),
      bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (y - sI 0 Ft.P)) Pt ∧
      (∀ y₀ : GeometricPoint Q0.X, Rk(hQ0.1,y₀,Xt) = rt0) ∧
      ∀ j (y₀ : GeometricPoint Q0.X), Rk(hQ0.1,y₀,(Ya j)) = ra0 j)
    (O : RelativeDmCotangentPresentation Q.toBase)
    (w₀ : St Q.X ⟶ St Wq(Q))
    (hw : w₀.vcomp (actFst (G := Tr) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tr)).left))
    (hw' : w₀.vcomp (groupSchemeActionProjectionPseudofunctor Tr Q) =
      Pseudofunctor.StrongTrans.id (St Q.X))
    {s₀ : St Q.X ⟶ St Wq(Q)} (us : s₀ ≫ groupSchemeActionProjectionPseudofunctor Tr Q ≅ 𝟙 (St Q.X)) :
    let t₀ := (actFst (G := Tr) Q.toBase).vcomp (schemeStackMap tY)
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
      (Ar : ∀ j, BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (BA j)),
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
    (∀ j, κ j ≠ 0) →
    let Tg := fun s : I(Q,Y) => tg(Y,hQ,Z,s)
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) ι) X
    let Lc := fun (j : Fin (n+1)) (ι : Fin 1 →₀ ℤ) => ((singleFunctor Mod[Q.X] 0).obj
      (if ι = κ (Fin.revPerm j) then EtaleOf (E₀ (u (Fin.revPerm j)).castSucc) ⊗
        EtaleOf (EA (Fin.revPerm j) (Fin.last (k (Fin.revPerm j)))) else 0))⟦(1 : ℤ)⟧
    ∀ (P : PrestableTheory Y (h₀+1) total) (μ : P.CurveModel) {V₀}
      (_ : bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V₀)
      (v : _) (_ : V₀ v)
    (A : D[Q.X]) (x : A ⟶ A)
    (w : ∀ i (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,h₀+1,total,𝟙 Y.over,i),s) →
      (A ⟶ Tg s))
    (Ft : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) A) (ew : _)
    (_ : bigJFixed_cartesian_orbit hQ Z pt hW act α g P μ v A x w ew)
    (_ : bigJFixed_based_model hQ T₀ φY P g ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m)
    (l : (dmStackDerivedPullback (schemeStackMap f.left) (SDM Y.scheme) (SDM F.scheme)).obj Z ⟶
      (dmStackDerivedPullback (schemeStackMap f.left) (SDM Y.scheme) (SDM F.scheme)).obj Z)
    (_ : bigJFixed_node_action (SDM F.scheme) (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase)
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)) Z α (schemeStackMap f.left) l)
    (t : Fin (n+1) → I(Q,Y))
    (L : ∀ j, Cell(Q.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,f,(u j).castSucc),t j))
    (R : ∀ j, Cell(Q.X,schemeStack Y.scheme;
      (xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,Fin.last (k j)),t j))
    (e : ∀ j, Tg (t j) ⟶ Tg (t j))
    (_ : ∀ j, bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) Z α (t j) (e j))
    {Zs : Fin (n+1) → D[Q.X]} (ζ : ∀ j, Tg (t j) ≅ Zs j)
    (_ : ∀ j, Triangle.mk (Ar j).p (Ar j).t (Ar j).m ∈ distTriang D[Q.X])
    (vi : ∀ j, (Ar j).P ⟶ (Ar j).P) (_ : ∀ j, (Ar j).t ≫ vi j = (Ar j).l ≫ (Ar j).t)
    (_ : ∀ j, vi j ≫ (Ar j).m = (Ar j).m)
    (_ : ∀ j, PerfectAmplitudeComplex Q.X hQ.1 (Ar j).P)
    {Ya Ca : Fin (n+1) → D[Q.X]} (Ta : ∀ j, Retract (Ya j) (Ar j).P)
    (_ : ∀ j, bigJFixed_spectral_retract ((fun v : (Ar j).P ⟶ (Ar j).P => v ≫ v)^[2]
      (vi j - 𝟙 (Ar j).P)) (Ta j))
    (ka : ∀ j, Ya j ⊞ Ca j ≅ (Ar j).P) (_ : ∀ j, biprod.inl ≫ (ka j).hom = (Ta j).i)
    (uo : Ft.P ⟶ Ft.P) {Y₀ Xt : D[Q.X]} (Pf : Retract Y₀ A) (Pt' : Retract Xt Ft.P),
    Triangle.mk Ft.p Ft.t Ft.m ∈ distTriang D[Q.X] →
    (complexDualMap x ≫ Ft.ψ = Ft.ψ ≫ Ft.l) →
    (Ft.p ≫ Ft.l = Ft.p ∧ Ft.t ≫ uo = Ft.l ≫ Ft.t ∧ uo ≫ Ft.m = Ft.m) →
    PerfectAmplitudeComplex Q.X hQ.1 Ft.P →
    bigJFixed_spectral_retract (x - sI 0 A) Pf →
    bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (uo - sI 0 Ft.P)) Pt' →
    (∀ y : GeometricPoint Q.X, Rk(hQ.1,y,Xt) = rt0) →
    (∀ j (y : GeometricPoint Q.X), Rk(hQ.1,y,(Ya j)) = ra0 j) →
    ∃ (r₀ : A ⟶ B₀) (rA : ∀ j, A ⟶ BA j)
      (C : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B₀),
      let Bi : Fin ((n+1)+1) → D[Q.X] := Fin.cons (α := fun _ => D[Q.X]) B₀ fun j => BA (Fin.revPerm j)
      let res : ∀ i, A ⟶ Bi i := Fin.cons (α := fun i => A ⟶ Bi i) r₀ fun j => rA (Fin.revPerm j)
      let Dp : ∀ i, BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) (Bi i) :=
        Fin.cons (α := fun i => BigJFixedBasedPiece _ (Bi i)) C fun j => Ar (Fin.revPerm j)
      let Yi : Fin ((n+1)+1) → D[Q.X] := Fin.cons (α := fun _ => D[Q.X]) C.P fun j => Ya (Fin.revPerm j)
      let va : ∀ i, (Dp i).P ⟶ (Dp i).P :=
        Fin.cons (α := fun i => (Dp i).P ⟶ (Dp i).P) (𝟙 C.P) fun j => vi (Fin.revPerm j)
      let Ti : ∀ i, Retract (Yi i) (Dp i).P :=
        Fin.cons (α := fun i => Retract (Yi i) (Dp i).P) (Retract.refl C.P) fun j => Ta (Fin.revPerm j)
      let Aw : Fin ((n+1)+1) → D[Q.X] := Fin.cons (α := fun _ => D[Q.X]) B₀ BA
      let opA : ∀ i, Aw i ⟶ Aw i :=
        Fin.cons (α := fun i => Aw i ⟶ Aw i) (d₀ - 𝟙 B₀) fun j => dA j - 𝟙 (BA j)
      let opZ : ∀ j, Zs j ⟶ Zs j := fun j => (ζ j).inv ≫ (e j - 𝟙 (Tg (t j))) ≫ (ζ j).hom
      let bw : ∀ j, Aw 0 ⟶ Zs j := fun j => b₀ (u j).castSucc (t j) (L j) ≫ (ζ j).hom
      let cw : ∀ j, Aw j.succ ⟶ Zs j := fun j => bA j (Fin.last (k j)) (t j) (R j) ≫ (ζ j).hom
      let rw : ∀ i, A ⟶ Aw i := Fin.cons (α := fun i => A ⟶ Aw i) r₀ rA
      bigJFixed_weight_normalization Aw Zs (x - 𝟙 A) opA opZ rw bw cw ∧
      (∀ j, opA 0 ≫ bw j = bw j ≫ opZ j) ∧
      (∀ j, opA j.succ ≫ cw j = cw j ≫ opZ j) ∧
      bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack Q) Bi (Dp 0) (fun j => Dp j.succ)
        Ft sI Lc res ∧
      (∀ {U V : D[Q.X]} (a : U ⟶ V), sI 0 U ≫ a = a ≫ sI 0 V) ∧
      (∀ U, sI 0 U = 𝟙 U) ∧
      Triangle.mk Ft.p Ft.t Ft.m ∈ distTriang D[Q.X] ∧
      bigJFixed_series_origin hQ T₀ φY f xF b₀ O (Dp 0) ∧
      (∀ i, Triangle.mk (Dp i).p (Dp i).t (Dp i).m ∈ distTriang D[Q.X]) ∧
      Ft.t ≫ uo = Ft.l ≫ Ft.t ∧
      (∀ i, (Dp i).t ≫ va i = (Dp i).l ≫ (Dp i).t) ∧
      (∀ i, va i ≫ (Dp i).m = (Dp i).m) ∧
      (∀ i, Epi ((homologyFunctor Mod[Q.X] 0).map (Dp i).t)) ∧
      PerfectAmplitudeComplex Q.X hQ.1 Ft.P ∧
      PerfectAmplitudeComplex Q.X hQ.1 (⨁ fun i => (Dp i).P) ∧
      (∀ A ∈ (List.ofFn fun j => Lc j 0).reverse,
        ∃ M : Mod[Q.X], Vec[Q.X] M ∧ Nonempty ((singleFunctor Mod[Q.X] (-1)).obj M ≅ A)) ∧
      (∀ A ∈ (List.ofFn fun j => Lc j 0).reverse, IsZero A) ∧
      bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (uo - sI 0 Ft.P)) Pt' ∧
      (∀ i, bigJFixed_spectral_retract ((fun v : (Dp i).P ⟶ (Dp i).P => v ≫ v)^[2]
        (va i - sI 0 (Dp i).P)) (Ti i)) ∧
      (∀ y : GeometricPoint Q.X, Rk(hQ.1,y,Xt) =
        ((List.ofFn fun j => Lc j 0).reverse.map (bigJFixed_point_rank hQ.1 y)).sum +
          Rk(hQ.1,y,(⨁ Yi))) ∧
      (Ti 0).r ≫ (Ti 0).i = 𝟙 (Dp 0).P ∧
      complexDualMap x ≫ Ft.ψ = Ft.ψ ≫ Ft.l ∧
      Ft.p ≫ Ft.l = Ft.p ∧ uo ≫ Ft.m = Ft.m ∧
      bigJFixed_spectral_retract (x - sI 0 A) Pf ∧
      ∀ {M : D[Q.X]} (_ : M ≅ ⨁ Ca), ∃ jY : (⨁ Yi) ⊞ M ≅ ⨁ fun i => (Dp i).P,
        biprod.inl ≫ jY.hom = biproduct.map (fun i => (Ti i).i) ∧
        ∀ j, rw 0 ≫ bw j = res 0 ≫ b₀ (u j).castSucc (t j) (L j) ≫ (ζ j).hom := by
  intro t₀ Z test k xF xA g B₀ BA d₀ dA b₀ bA E₀ EA rA' Ar ho hl ha hr hc hb hκ Tg sI Lc
    P μ V₀ hV v hv A x w Ft ew orb mod l hnl t L R e act' Zs ζ tri vi hvi hvm hP Ya Ca Ta hTa ka hka
    uo Y₀ Xt Pf Pt' hm hψl ht hPt hPf₀ hp rkT rkY
  obtain ⟨r₀,rA,C,horig,hser,tri',hvi',hvm',hH,hD,hY,hti,hT₀,hj,lines,weight,hbw,hcw⟩ :=
    bigJFixed_class_series hQ t₀ w₀ hw hw' us T₀ φY hK O z₀ hz pt hW act α f u σ d β total X p q gl
      tag lift glued degree ι free fix @test B₀ BA d₀ dA b₀ bA E₀ EA rA' Ar κ ho hl ha hr P μ hV v hv
      A x w Ft ew orb mod l hnl t L R e act' ζ tri vi hvi hvm hP Ta hTa ka hka
  refine ⟨r₀,rA,C,weight,hbw,hcw,hser,fun a => derivedUnitAction_naturality a,
    bigJFixed_character_zero (Q.toBase.vcomp (schemeStackMap z₀.left)),hm,horig,tri',ht.2.1,
    hvi',hvm',hH,hPt,hY,fun a ha => (lines hκ a ha).2,fun a ha => (lines hκ a ha).1,
    hp,hti,?_,hT₀,hψl,ht.1,ht.2.2,hPf₀,?_⟩
  · intro y
    exact bigJFixed_class_rank_joined tY T₀ φY hK z₀ hz pt hW act α f u σ d β total X p q gl
      tag lift glued degree free fix hQ ι κ rt0 ra0 @data E₀ EA hc hb y Xt C.P Ya (hD 0)
      (fun j => perfectAmplitudeComplex_of_retract (Ta j) (hP j)) (rkT y)
      (bigJFixed_series_origin_rank hQ T₀ φY f xF b₀ O C horig y) (fun j => rkY j y)
  · intro M eM
    obtain ⟨jY,hjl⟩ := hj eM
    exact ⟨jY,hjl,fun _ => rfl⟩

end HodgeAtoms.Stack
