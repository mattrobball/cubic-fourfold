module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_labels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_line
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso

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

omit hw hw' hK hz glued degree free fix in
/-- The dual of the smoothing line may be read on isomorphic lines. -/
theorem bigJFixed_series_smoothing_line {A A' B : StackFiniteLocallyFreeModule Q.X}
    (e : Nonempty (A.carrier ≅ A'.carrier)) {M : Mod[Q.X]}
    (h : Nonempty (EtaleOf (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor A' B)) ≅ M)) :
    Nonempty (EtaleOf (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor A B)) ≅ M) := by
  obtain ⟨e₁⟩ := stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso e (N := B) (N' := B) ⟨Iso.refl _⟩
  obtain ⟨e₂⟩ := stackFiniteLocallyFree_dual_toEtale_of_carrier_iso e₁
  obtain ⟨e₃⟩ := h
  exact ⟨(SheafOfModules.restrictScalars (structureSheafComparison _).hom).mapIso e₂ ≪≫ e₃⟩

include hw hw' hK hz glued degree free fix in
seal unboundedTotalDirectImage dmStackDerivedPullback in
set_option cleanup.letToHave false in
/-- The ordered comparison with all data in the original order of the arms: the marks survive on the
glued curve, and at every nonzero character the weights of the centre, of the arms, of the nodes and
of the total fit in the moving diagram. The lines of the centre may be replaced by isomorphic
ones. -/
theorem bigJFixed_series_ordered :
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
    ∀ (C : Fin (m+1) → StackFiniteLocallyFreeModule Q.X)
      (_ : ∀ l, Nonempty ((C l).carrier ≅ (E₀ l).carrier)),
    let N := Fin.cons (α := fun _ : Fin ((n+1)+1) => ℕ) (m+1) (fun j => k j + 1)
    let L := Fin.cons (α := fun i => Fin (N i) → StackFiniteLocallyFreeModule Q.X) C EA
    let r := Fin.cons (α := fun i => Fin (N i) → ∀ R : CommRingCat.{0},
      (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤)) (fun _ _ _ => 1) rA
    let Tg := fun s : I(Q,Y) => tg(Y,hQ,Z,s)
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) ι) X
    let Lc := fun (j : Fin (n+1)) (ι : Fin 1 →₀ ℤ) => ((singleFunctor Mod[Q.X] 0).obj
      (if ι = κ (Fin.revPerm j) then EtaleOf (E₀ (u (Fin.revPerm j)).castSucc) ⊗
        EtaleOf (EA (Fin.revPerm j) (Fin.last (k (Fin.revPerm j)))) else 0))⟦(1 : ℤ)⟧
    ∃ (part : Fin (h₀+1) → Fin ((n+1)+1)) (lab : ∀ a, Fin (N (part a))),
    let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
    code (Fin.last h₀) = ⟨0,Fin.last m⟩ ∧
    (∀ a : Fin h₀, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
    (∀ j (a : Fin (k j)),
      code ((Finset.univ.filter fun a => σ a = u j).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
    ∀ (P : PrestableTheory Y (h₀+1) total) (μ : P.CurveModel) {V₀},
      bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V₀ →
      ∀ v, V₀ v →
      (∀ j, BigJFixedSurvivor (g.left.vcomp P.p) v μ.b j (L (part j) (lab j)) (r (part j) (lab j))) ∧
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
    (i : Fin 1 →₀ ℤ) (_ : i ≠ 0)
    {Fc : D[Q.X]} (R₁ : Retract Fc B₀) (_ : bigJFixed_spectral_retract (d₀ - sI i B₀) R₁)
    {Fi : Fin (n+1) → D[Q.X]} (Rb : ∀ j, Retract (Fi j) (BA j))
    (_ : ∀ j, bigJFixed_spectral_retract (dA j - sI i (BA j)) (Rb j))
    {Nd : Fin (n+1) → D[Q.X]} (Tn : ∀ j, Retract (Nd j) (Tg (t j)))
    (_ : ∀ j, bigJFixed_spectral_retract (e j - sI i (Tg (t j))) (Tn j))
    (N : Fin (n+1) → StackFiniteLocallyFreeModule Q.X) (Pn : Fin (n+1) → Mod[Q.X])
    (_ : ∀ j, Vec[Q.X] (Pn j)) (_ : ∀ j, Nonempty (EtaleOf (N j) ≅ (Pn j).dual))
    (_ : ∀ j, Nonempty (complexDual (Nd j) ≅ (singleFunctor _ 0).obj (Pn j)))
    {Ya Ea : Fin (n+1) → D[Q.X]} (Ta : ∀ j, Retract (Ya j) (Ar j).P)
    (_ : ∀ j, bigJFixed_spectral_retract ((fun v : (Ar j).P ⟶ (Ar j).P => v ≫ v)^[2]
      (vi j - sI i (Ar j).P)) (Ta j))
    (_ : ∀ j, ∃ (a : Ea j ⟶ complexDual (Fi j)) (δ : Ya j ⟶ (Ea j)⟦(1 : ℤ)⟧),
      Triangle.mk a (complexDualMap (Rb j).r ≫ ((Ar j).ψ ≫ (Ar j).t) ≫ (Ta j).r) δ ∈
        distTriang D[Q.X])
    {X : D[Q.X]} (Pt : Retract X Ft.P)
    (_ : bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (y - sI i Ft.P)) Pt)
    (_ : ∀ y : GeometricPoint Q.X, Rk(hQ.1,y,X) =
      ((List.ofFn fun j => Lc j i).reverse.map (bigJFixed_point_rank hQ.1 y)).sum +
        Rk(hQ.1,y,(⨁ (Fin.cons (α := fun _ => D[Q.X]) 0 (fun j => Ya (Fin.revPerm j))))))
    {Rc R₀ A₁ : D[Q.X]} (Θ : Rc ≅ complexDual A) (Pr : Retract R₀ Rc) (aR : Rc ⟶ Rc)
    (_ : bigJFixed_spectral_retract (aR - sI i Rc) Pr) (_ : aR ≫ Θ.hom = Θ.hom ≫ complexDualMap x)
    (_ : Θ.hom ≫ (Ft.ψ ≫ Ft.t) ≫ Pt.r ≫ Pt.i = Pr.r ≫ Pr.i ≫ Θ.hom ≫ (Ft.ψ ≫ Ft.t))
    {l : A₁ ⟶ R₀} {δ : X ⟶ A₁⟦(1 : ℤ)⟧}
    (_ : Triangle.mk l (Pr.i ≫ Θ.hom ≫ (Ft.ψ ≫ Ft.t) ≫ Pt.r) δ ∈ distTriang D[Q.X])
    (hit miss : D[Q.X] → Prop) (_ : hit A₁) (_ : miss A₁)
    (T : D[Q.X]) (Rarm : Fin (n+1) → D[Q.X]) (_ : Nonempty (complexDual Fc ≅ T))
    (_ : ∀ j, Nonempty (Ea j ≅ Rarm j)),
    let Sm := fun j => if i = κ j then stackFiniteLocallyFree_dual
      (stackFiniteLocallyFree_tensor (C (u j).castSucc) (EA j (Fin.last (k j)))) else stackFiniteLocallyFree_zero Q.X
    ∃ A₀ A₁ : D[Q.X], hit A₀ ∧ miss A₀ ∧
        Nonempty (A₁ ≅ ⨁ (Fin.cons (α := fun _ => D[Q.X]) T Rarm)) ∧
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
          (∀ j, Nonempty (EtaleOf (N j) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (Sm j) ≅ (R₀ j).dual)) := by
  intro Z test k xF xA g B₀ BA d₀ dA b₀ bA E₀ EA rA Ar κ ho hl ha hr hc hb C hC N L r Tg sI Lc
  obtain ⟨part',lab',c₁,c₂,c₃,out⟩ := bigJFixed_series_apply hQ t₀ w₀ hw hw' us T₀ φY hK O z₀ hz pt hW act
    α f u σ d β total X p q gl tag lift glued degree ι free fix test B₀ BA d₀ dA b₀ bA E₀ EA rA Ar κ ho hl
    ha hr
  have two : ∀ j : Fin (n+1), Fin.revPerm (Fin.revPerm j) = j := fun j => by
    rw [Fin.revPerm_apply,Fin.revPerm_apply,Fin.rev_rev]
  have E₁ : ∀ a : (Σ i, Fin (N i)), Nonempty ((Fin.cons (α := fun i => Fin (N i) → StackFiniteLocallyFreeModule Q.X) C EA
      a.1 a.2 : StackFiniteLocallyFreeModule Q.X).carrier ≅
      (Fin.cons (α := fun i => Fin (N i) → StackFiniteLocallyFreeModule Q.X) E₀ EA a.1 a.2 :
        StackFiniteLocallyFreeModule Q.X).carrier) := by
    rintro ⟨i,l⟩
    induction i using Fin.cases with
    | zero => exact hC l
    | succ j => exact ⟨Iso.refl _⟩
  have lab₁ : ∃ (part : Fin (h₀+1) → Fin ((n+1)+1)) (lab : ∀ a, Fin (N (part a))),
      let code := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
      code (Fin.last h₀) = ⟨0,Fin.last m⟩ ∧
      (∀ a : Fin h₀, σ a ∉ Set.range u → code a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
      (∀ j (a : Fin (k j)),
        code ((Finset.univ.filter fun a => σ a = u j).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
      ∀ (P : PrestableTheory Y (h₀+1) total) (μ : P.CurveModel) {V₀},
        bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V₀ →
        ∀ v, V₀ v → ∀ j, BigJFixedSurvivor (g.left.vcomp P.p) v μ.b j
          (Fin.cons (α := fun i => Fin (N i) → StackFiniteLocallyFreeModule Q.X) E₀ EA (part j) (lab j))
          (r (part j) (lab j)) := by
    have h := bigJFixed_series_labels u σ k (fun j => (Finset.univ.filter fun a => σ a = u j).orderEmbOfFin rfl)
      E₀ (fun _ _ _ => 1) EA rA (fun j E s => ∀ (P : PrestableTheory Y (h₀+1) total) (μ : P.CurveModel) {V₀},
        bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tr Q) w₀ us actY t₀ g P V₀ →
        ∀ v, V₀ v → BigJFixedSurvivor (g.left.vcomp P.p) v μ.b j E s)
      part' lab' c₁ c₂ c₃ (fun j P μ V₀ hV v hv => (out P μ hV v hv).1 j)
    obtain ⟨part,lab,l₁,l₂,l₃,l₄⟩ := h
    exact ⟨part,lab,l₁,l₂,l₃,fun P μ V₀ hV v hv j => l₄ j P μ hV v hv⟩
  obtain ⟨part,lab,l₁,l₂,l₃,l₄⟩ := lab₁
  refine ⟨part,lab,l₁,l₂,l₃,fun P μ V₀ hV v hv => ⟨fun j => ?_,?_⟩⟩
  · obtain ⟨e₁⟩ := E₁ ⟨part j,lab j⟩
    exact bigJFixed_series_line_survivor e₁ (l₄ P μ hV v hv j)
  intro A x w Ft ew orb mod y hy hY perf t L' R' e act' tri vi hvi hvm hP i hi Fc R₁ hR₁ Fi Rb hRb Nd Tn hTn
    N' Pn hpN hdN hwN Ya Ea Ta hTa hEa X Pt hPt hrk Rc R₀ A₁ Θ Pr aR hPr hΘ hf l δ' htri hit miss hh hm
    T Rarm hT hR
  have res := bigJFixed_series_moving_diagram hQ T₀ φY pt hW act α _ _ _ _ _ _ _ _ _ _ _ O _ g P μ v
    z₀ hz i hi (fun j => E₀ (u j).castSucc) (fun j => EA j (Fin.last (k j)))
    (fun j => hc _) (fun j => hb j _) κ (out P μ hV v hv).2 A x w Ft ew orb mod y hy hY perf
    (fun j => t (Fin.revPerm j)) (fun j => L' (Fin.revPerm j)) (fun j => R' (Fin.revPerm j))
    (fun j => e (Fin.revPerm j)) (fun j => act' (Fin.revPerm j)) (fun j => tri (Fin.revPerm j))
    (fun j => vi (Fin.revPerm j)) (fun j => hvi (Fin.revPerm j)) (fun j => hvm (Fin.revPerm j))
    (fun j => hP (Fin.revPerm j)) R₁ hR₁ (fun j => Rb (Fin.revPerm j)) (fun j => hRb (Fin.revPerm j))
    (fun j => Tn (Fin.revPerm j)) (fun j => hTn (Fin.revPerm j)) N' Pn hpN hdN
    (fun j => by rw [two j]; exact hwN j)
    (fun j => Ta (Fin.revPerm j)) (fun j => hTa (Fin.revPerm j)) (fun j => hEa (Fin.revPerm j)) Pt hPt hrk
    Θ Pr aR hPr hΘ hf htri hit miss hh hm T Rarm hT (fun j => by rw [two j]; exact hR j)
  obtain ⟨A₀,A₂,p₁,p₂,p₃,NT,WN,M₁,M₂,V₁,V₂,V₃,V₄,m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₀,q₁,q₂,q₃,q₄,q₅,q₆,q₇,q₈,q₉,
    q₀,qs⟩ := res
  refine ⟨A₀,A₂,p₁,p₂,p₃,NT,WN,M₁,M₂,V₁,V₂,V₃,V₄,m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉,m₀,q₁,q₂,q₃,q₄,q₅,q₆,q₇,q₈,q₉,
    q₀,fun j => ?_⟩
  have hs := qs j
  by_cases hj : i = κ j
  · simp only [ite_eq_left hj] at hs ⊢
    exact bigJFixed_series_smoothing_line (hC _) hs
  · simp only [ite_eq_right hj] at hs ⊢
    exact hs

end HodgeAtoms.Stack
