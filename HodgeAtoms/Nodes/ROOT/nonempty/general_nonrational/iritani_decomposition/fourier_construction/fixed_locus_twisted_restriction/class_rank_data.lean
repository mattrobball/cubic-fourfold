module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_tail
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_rank_nodes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_lines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_explicit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory
open HodgeAtoms.Stack DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "pt₀" => (⟨schemeStack SC, 𝟙 (schemeStack SC).toSchPseudofunctor⟩ : StackOver SC)
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z
local notation "dtri(" hY "," hM "," hN "," t "," g "," c ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN c

local notation "Tor₁" => (splitTorusOver SC (ULift.{0} (Fin 1))).X
local notation "Hom" => StackOver.Hom
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack SC)) inferInstance _ _ _
local notation "valAt(" f "," V "," z ")" => (((Over.Hom.left f).app V).toFunctor.obj z).down.as
local notation "Bz(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)


open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] degreeStableMapProperty_isClosed
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "proj[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Degree(" Y "," h "," d ")" => (degreeStableMapProperty Y h d).fullsubcategory
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p
local notation "atQ(" j "," p ")" => @CategoryStruct.comp (Over (schemeStack SC)) inferInstance _ _ _ j p
local notation "cnt(" σ "," u "," j ")" => (Finset.univ.filter fun a => σ a = u j).card
local notation "Kc(" PY "," Y ")" => (PY).cotangentObject (dm (SmoothProjectiveComplexVariety.scheme Y)) bas
local notation "Ab(" P ")" => (⟨(P).B,(P).theory.b⟩ : StackOver SC)
local notation "ptY(" z "," cover ")" => ((z ≫ (Iso₀).hom.hom.hom) ≫ (cover).hom.hom)
local notation "tgt(" cover ")" => ((Iso₀).hom.hom.hom.left ≫ (cover).hom.hom.left)
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ
local notation "Wq(" Q ")" => StackOver.X (groupSchemeActionProduct Tor₁ Q)

local notation "PB" => stackFiniteLocallyFree_pullback
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M
open MarkedCurveSections
attribute [local irreducible] dmStackDerivedPullback inducedEtaleRingedToposMorphism
  RelativeDmCotangentPresentation.cotangentObject

variable {q : ℕ} {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    (z₀ : Over.mk (𝟙 SC) ⟶ Tor₁)
    -- the node
    (PY : RelativeDmCotangentPresentation (sm Y.structureMap))
    (PF : RelativeDmCotangentPresentation (sm F.structureMap))
    (Rt : Retract (complexDual (PF.cotangentObject (dm F.scheme) bas))
      ((dmStackDerivedPullback (sm i.left) (dm Y.scheme) (dm F.scheme)).obj
        (complexDual (PY.cotangentObject (dm Y.scheme) bas))))

variable (cover : T₁ ⟶ T₁)
    (aY : DmStackGroupAction (G := (T₁).X) (schemeStack Y.scheme) (sm Y.structureMap))
    (hW : IsDeligneMumford GP((T₁).X,Y))
    (act : StackInGroupoids.Hom GP((T₁).X,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (dm Y.scheme) hW).obj (complexDual Kc(PY,Y)) ⟶
      (dmStackDerivedPullback proj[(T₁).X,Y] (dm Y.scheme) hW).obj (complexDual Kc(PY,Y)))

variable (ℓ : (pull(sm i.left,dm Y.scheme,dm F.scheme)).obj (complexDual Kc(PY,Y)) ⟶
      (pull(sm i.left,dm Y.scheme,dm F.scheme)).obj (complexDual Kc(PY,Y)))
    (hℓ : bigJFixed_node_action (dm F.scheme) (dm Y.scheme) hW proj[(T₁).X,Y] act
      (actFst (G := (T₁).X) YS(Y).toBase)
      ((sm F.structureMap).vcomp (sm ptY(z₀,cover).left)) (complexDual Kc(PY,Y)) α (sm i.left) ℓ)

variable {m h : ℕ} (u : Fin (q+1) ↪ Fin m) (σ : Fin h → Fin m)
    (d : H₂(F)) (β : Fin (q+1) → H₂(Y)) (total : H₂(Y)) (W : FppfSliceStack SC)
    (pc : W.val ⟶ Degree(F,m+1,d))
    (pa : ∀ j, W.val ⟶ Degree(Y,cnt(σ,u,j)+1,β j))
    (gl : W.val ⟶ Degree(Y,h+1,total))
    (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 SC) (cnt(σ,u,j)+1) → Prop)
    (lift : ∀ (U : Over SC) j, MarkedMapObject Y.over.hom U.hom (cnt(σ,u,j)+1) → Prop)
    (glued : bigJFixed_isOrderedGluing i u σ d β total W pc pa gl tag lift)

variable {Ba : Fin (q+1) → FppfSliceStack SC} (hJ : ∀ j, IsSeparatedDMFiniteType (OnBase (Ba j)))
    (curve : ∀ j, PrestableTheory Y (cnt(σ,u,j)+1) (β j))
    (maps : ∀ j, Hom (OnBase (Ba j)) Ab(curve j))
    (ends : ∀ j, Hom (OnBase (Ba j)) (schemeOverStack F.over))
    (incl : ∀ j, Hom (OnBase (Ba j)) M(Y,cnt(σ,u,j)+1,β j))
    (weight : ∀ j, Fin (cnt(σ,u,j)+1) → ULift.{0} (Fin 1) →₀ ℤ)
    (line : ∀ j, Fin (cnt(σ,u,j)+1) → StackFiniteLocallyFreeModule (OnBase (Ba j)).X)
    (rankL : ∀ j l x t, ((line j l).pullback x).rank t = 1)

variable (T₂ : PrestableTheory F (m+1) d)
    (μ₂ : T₂.CurveModel)

variable {U Z₀ : StackOver SC}
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0) {m₁ m₀ : ℕ}
    (hZ₀ : IsSeparatedDMFiniteType Z₀) (p₀ : Hom Z₀ pt₀) (f₀ : Hom U Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack SC) p₀.left hZ₀.1 hpt.1)

variable (inc : Hom U (OnBase W)) (wa : ∀ j, Hom U (OnBase (Ba j)))
    (cI : ∀ j, Nonempty Cell(U.X,M(Y,cnt(σ,u,j)+1,β j).X;(wa j).left.vcomp (incl j).left,
      (atQ(inc,real(W,Y,cnt(σ,u,j)+1,β j,pa j)) : Hom U M(Y,cnt(σ,u,j)+1,β j)).left))
    {R₀ : StackOver SC} (ιf : Hom Z₀ R₀) (ψ : Hom (OnBase W) R₀)
    (comm : Nonempty Cell(U.X,R₀.X;f₀.left.vcomp ιf.left,inc.left.vcomp ψ.left))

variable (P : PrestableTheory Y (h+1) total) (curveT : P.CurveModel) (rk₀ : ℤ)

variable (fam :
    ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)

    (inc : StackOver.Hom Q (OnBase W)) (f₀ : StackOver.Hom Q Z₀)
    (_ : Nonempty Cell(Q.X,R₀.X; f₀.left.vcomp ιf.left, inc.left.vcomp ψ.left))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct Tor₁ Q).X),
    u₀.vcomp (actFst (G := Tor₁) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tor₁)).left) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct Tor₁ Q).X),
    sQ.vcomp (actFst (G := Tor₁) Q.toBase) = Q.toBase.vcomp (schemeStackMap z₀.left) →
    ∀ (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tor₁ Q) = Pseudofunctor.StrongTrans.id (St Q.X))
    (O : RelativeDmCotangentPresentation Q.toBase),
    let x : StackOver.Hom Q M(Y,(h+1),total) := atQ(inc,real(W,Y,(h+1),total,gl))
    let tgt := (actFst (G := Tor₁) Q.toBase).vcomp (schemeStackMap (tgt(cover)))
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let sI := fun (i : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) X
    ∃ V₀, @bigJFixed_section_loops Y (h+1) total Q _ (groupSchemeActionProjectionPseudofunctor Tor₁ Q) u₀ sQ us (T₁).X inferInstance aY tgt x P V₀ ∧
    ∃ v, V₀ v ∧
    ∃ (B : D[Q.X]) (s : B ⟶ B)
      (evs : ∀ (j : Fin (h+1)) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
        Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,(h+1),total,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (B ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual Kc(PY,Y))))
      (Ft : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)
      (y : Ft.P ⟶ Ft.P) (Y₀ X₀ : D[Q.X]) (Pf : Retract Y₀ B) (Pt : Retract X₀ Ft.P),
    (∃ ew, bigJFixed_cartesian_orbit hQ (complexDual Kc(PY,Y)) ptY(z₀,cover) hW act α x P curveT v B s evs ew ∧
      bigJFixed_based_model hQ PY (Iso.refl Kc(PY,Y)) P x ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m) ∧
    Triangle.mk Ft.p Ft.t Ft.m ∈ distTriang D[Q.X] ∧
    complexDualMap s ≫ Ft.ψ = Ft.ψ ≫ Ft.l ∧
    (Ft.p ≫ Ft.l = Ft.p ∧ Ft.t ≫ y = Ft.l ≫ Ft.t ∧ y ≫ Ft.m = Ft.m) ∧
    Epi ((homologyFunctor (DifferentialStackModules Q.X) 0).map Ft.t) ∧
    PerfectAmplitudeComplex Q.X hQ.1 Ft.P ∧
    (∃ K : (etaleLocallyPerfect Q.X.toSchPseudofunctor).FullSubcategory,
      Nonempty (B ≅ (etaleDerivedModuleEquivalence Q.X hQ.1).functor.obj K.obj.obj)) ∧
    bigJFixed_spectral_retract (s - sI 0 B) Pf ∧
    bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (y - sI 0 Ft.P)) Pt ∧
    (∀ q : GeometricPoint Q.X, bigJFixed_point_rank hQ.1 q X₀ = rk₀) ∧
    ∀ (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Z₀.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) v)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) v)
      (Sp : SpaceRep f₀.left v)
      (_ : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk Sp.toBase))
      {D₀ : StackOver base} {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D₀ t)
      (q : StackOver.Hom Q D₀) (a : SmoothAtlas D₀.X.toSchPseudofunctor),
      let P₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := q.left) hQ.1 hD.1 a
      ∃ (p₁ : StackOver.Hom Q pt₀) (hf : p₁.left = q.left.vcomp D₀.toBase)
        (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := schemeStack base) p₁.left hQ.1 hpt.1)
        (_ : BehrendFantechiConeWitness hQ hpt p₁ E' m₁ m₀)
        (_ : StackCotangentTransitivityForComposite (X := Q.X) (B := D₀.X) (S := schemeStack base)
          q.left D₀.toBase hQ.1 hD.1 hpt.1 P₀ (hf ▸ E'.presentation))
        (e₀ : (f₀.left ≫ p₀.left :
            Q.X.toSchPseudofunctor ⟶ (schemeStack base).toSchPseudofunctor) ≅
          p₁.left ≫ (𝟙 (schemeStack base) : StackInGroupoids.Hom (schemeStack base) (schemeStack base))),
        F₀.IsBaseChangeCompatible E' f₀.left (𝟙 (schemeStack base)) e₀ ∧
        E'.presentation.base = schemeStackSmoothAtlas base ∧
        ∃ (β : (DerivedCategory.Q.obj E'.resolution : D[Q.X]) ⟶ complexDual Y₀)
          (δ : X₀ ⟶ (shiftFunctor D[Q.X] (1 : ℤ)).obj (DerivedCategory.Q.obj E'.resolution))
          (φ' : (DerivedCategory.Q.obj E'.resolution : D[Q.X]) ⟶ O.cotangentObject hQ.1 (SDM base).isAlgebraicStack),
          Triangle.mk β (complexDualMap Pf.r ≫ (Ft.ψ ≫ Ft.t) ≫ Pt.r) δ ∈ distTriang D[Q.X] ∧
          β ≫ complexDualMap Pf.r ≫ Ft.ψ = φ' ≫ Ft.p ∧
          δ ≫ (shiftFunctor D[Q.X] (1 : ℤ)).map φ' = Pt.i ≫ Ft.m ∧
          IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules Q.X) 0).map φ') ∧
          ∀ n : ℤ, n = -1 → Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules Q.X) n).map φ'))

variable (test : ∀ {Q : StackOver SC} (hQ : IsSeparatedDMFiniteType Q) (_ : Nonempty (GeometricPoint Q.X))
      (u₀ : St Q.X ⟶ St Wq(Q))
      (_ : u₀.vcomp (actFst (G := Tor₁) Q.toBase) = Q.toBase.vcomp (sm (MonObj.one (X := Tor₁)).left))
      (_ : u₀.vcomp (groupSchemeActionProjectionPseudofunctor Tor₁ Q) = Pseudofunctor.StrongTrans.id (St Q.X))
      (sQ : St Q.X ⟶ St Wq(Q))
      (_ : sQ.vcomp (actFst (G := Tor₁) Q.toBase) = Q.toBase.vcomp (sm z₀.left))
      (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tor₁ Q) = Pseudofunctor.StrongTrans.id (St Q.X))
      {k : ℕ} {δ₁ : H₂(Y)} (g : Hom Q M(Y,k,δ₁)),
      ∃ P : PrestableTheory Y k δ₁, (∃ Θ, bigJFixed_curve_recovery P.theory PY (Iso.refl Kc(PY,Y)) Θ) ∧
      ∀ μ : P.CurveModel, ∃ V, bigJFixed_section_loops
        (groupSchemeActionProjectionPseudofunctor Tor₁ Q) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq)
        aY ((actFst (G := Tor₁) Q.toBase).vcomp (sm tgt(cover))) g P V ∧
      ∀ ω, V ω →
      ∃ d w, bigJFixed_cartesian_orbit hQ (complexDual Kc(PY,Y)) ptY(z₀,cover) hW act α g P μ ω _ d w (Iso.refl _))

variable (κa : ∀ j, Fin (cnt(σ,u,j)+1) → Fin 1 →₀ ℤ)
    (hκa : ∀ j l, up[κa j l] = weight j l)
    (Xa Na : ∀ j, D[(OnBase (Ba j)).X])
    (aa : ∀ j, Xa j ⟶ (dmStackDerivedPullback (ends j).left (dm F.scheme) (hJ j).1).obj
      (complexDual (PF.cotangentObject (dm F.scheme) bas)))
    (rkA : Fin (q+1) → ℤ)

variable (armQ : ∀ idx : Fin (q+1),
    ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (w : Hom Q (OnBase (Ba idx)))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct Tor₁ Q).X),
    u₀.vcomp (actFst (G := Tor₁) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := Tor₁)).left) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct Tor₁ Q).X),
    sQ ≫ₛ actFst (G := Tor₁) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left →
    ∀ (hq : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor Tor₁ Q = Pseudofunctor.StrongTrans.id (St Q.X))
    (_hid : u₀.vcomp (groupSchemeActionProjectionPseudofunctor Tor₁ Q) = Pseudofunctor.StrongTrans.id (St Q.X))
    (x : Hom Q M(Y,(cnt(σ,u,idx)+1),(β idx))) (_c : Cell(Q.X,M(Y,(cnt(σ,u,idx)+1),(β idx)).X; w.left.vcomp (incl idx).left, x.left))
    (O : RelativeDmCotangentPresentation Q.toBase)
    {B C : StackInGroupoids.{0}} (j : StackInGroupoids.Hom Q.X B)
    (pK : StackInGroupoids.Hom B C) (projA : StackInGroupoids.Hom C (OnBase (Ba idx)).X)
    (_fac : Cell(Q.X,(OnBase (Ba idx)).X; w.left, (j.vcomp pK).vcomp projA))
    (κ : Fin (cnt(σ,u,idx)+1) → Fin 1 →₀ ℤ) (_hκ : ∀ i, up[κ i] = weight idx i),
    let tgt := actFst (G := Tor₁) Q.toBase ≫ₛ schemeStackMap (((Iso₀).hom.hom.hom).left ≫ cover.hom.hom.left)
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let pt := (z₀ ≫ (Iso₀).hom.hom.hom) ≫ cover.hom.hom
    let mono := fun (κ : Fin 1 →₀ ℤ) (R : CommRingCat.{0}) (y : (St Q.X).obj ⟨op (Spec R)⟩) =>
      (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap z₀.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj y).down.as.op) (splitTorusMonomial base κ)
    ∃ (BA : D[Q.X]) (dA : BA ⟶ BA)
      (bA : ∀ l (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;x.left.vcomp ev(Y,(cnt(σ,u,idx)+1),(β idx),𝟙 Y.over,l),s) →
        (BA ⟶ tg(Y,hQ,(complexDual Kc(PY,Y)),s)))
      (Ar : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) BA)
      (y : Ar.P ⟶ Ar.P) (Ya Ca : D[Q.X]) (Ta : Retract Ya Ar.P) (ka : Ya ⊞ Ca ≅ Ar.P)
      (Fs : D[Q.X]) (Ps : Retract Fs BA),
    (∃ (P : PrestableTheory Y (cnt(σ,u,idx)+1) (β idx)) (crv : P.CurveModel)
      (V₀ : Cell(Q.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p) → Prop)
      (ω : Cell(Q.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
      @bigJFixed_section_loops Y (cnt(σ,u,idx)+1) (β idx) Q _ (groupSchemeActionProjectionPseudofunctor Tor₁ Q) u₀ sQ us (T₁).X inferInstance aY tgt x P V₀ ∧ V₀ ω ∧
      (∀ l, BigJFixedSurvivor (x.left.vcomp P.p) ω crv.b l (PB j (PB pK (PB projA (line idx l)))) (mono (κ l))) ∧
      ∃ ew, bigJFixed_cartesian_orbit hQ (complexDual Kc(PY,Y)) pt hW act α x P crv ω BA dA bA ew ∧
        bigJFixed_based_model hQ PY (Iso.refl Kc(PY,Y)) P x ew ω Ar.t Ar.l Ar.ψ O Ar.p Ar.m) ∧
    (Ar.t ≫ y = Ar.l ≫ Ar.t ∧ y ≫ Ar.m = Ar.m) ∧
    Triangle.mk Ar.p Ar.t Ar.m ∈ distTriang D[Q.X] ∧
    PerfectAmplitudeComplex Q.X hQ.1 Ar.P ∧
    bigJFixed_spectral_retract ((fun v : Ar.P ⟶ Ar.P => v ≫ v)^[2] (y - 𝟙 Ar.P)) Ta ∧
    biprod.inl ≫ ka.hom = Ta.i ∧
    Nonempty ((dmStackDerivedPullback w.left (hJ idx).1 hQ.1).obj (Na idx) ≅ Ca) ∧
    bigJFixed_based_domain (Q := Q) (B := Ab(curve idx)) hQ.1 (SDM base).isAlgebraicStack O
      (curve idx).theory.hB (w.left ≫ (maps idx).left) Ar.m ∧
    (∀ z : GeometricPoint Q.X, bigJFixed_point_rank hQ.1 z Ya = rkA idx) ∧
    bigJFixed_spectral_retract (dA - 𝟙 BA) Ps ∧
    (∀ (t' t : I(Q,Y)) (R : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp ev(Y,(cnt(σ,u,idx)+1),(β idx),𝟙 Y.over,(Fin.last (cnt(σ,u,idx)))),t'))
        (ι₁ : Cell(Q.X,schemeStack Y.scheme;t',t)),
      bA (Fin.last (cnt(σ,u,idx))) t (R ≪≫ ι₁) = bA (Fin.last (cnt(σ,u,idx))) t' R ≫ (dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ι₁).hom.app (complexDual Kc(PY,Y))) ∧
    ∀ {U C : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (hC : IsDeligneMumford C)
      (b : StackInGroupoids.Hom U (OnBase (Ba idx)).X) (h : StackInGroupoids.Hom Q.X U)
      (q : StackInGroupoids.Hom U (schemeStack F.over.left))
      (pr : StackInGroupoids.Hom C (schemeStack F.over.left)) (uB : StackInGroupoids.Hom Q.X C)
      (_c₁ : Cell(Q.X,(OnBase (Ba idx)).X; h.vcomp b,w.left))
      (εr : Cell(U,schemeStack F.over.left; b.vcomp (ends idx).left,q))
      (η₁ : Cell(Q.X,schemeStack F.over.left; h.vcomp q,uB.vcomp pr))
      (ζ' : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp ev(Y,(cnt(σ,u,idx)+1),(β idx),𝟙 Y.over,(Fin.last (cnt(σ,u,idx)))),(uB.vcomp pr).vcomp (sm i.left))),
    ∃ ρ : (dmStackDerivedPullback h hU hQ.1).obj ((dmStackDerivedPullback b (hJ idx).1 hU).obj (Xa idx)) ≅ Fs,
      (dmStackDerivedPullback h hU hQ.1).map
        ((dmStackDerivedPullback b (hJ idx).1 hU).map (aa idx) ≫
          ((dmDerivedPullbackCompIso (ends idx).left b (SDM F.over.left) (hJ idx).1 hU).symm ≪≫
            dmEtaleDerivedTwoMorphism (SDM F.over.left) hU εr).hom.app (complexDual (PF.cotangentObject (dm F.scheme) bas))) ≫
        (dmEtaleDerivedTriangleComparison q h (uB.vcomp pr) η₁ hU (SDM F.over.left) hQ.1).hom.app (complexDual (PF.cotangentObject (dm F.scheme) bas)) ≫
        (dmDerivedPullbackCompIso pr uB (SDM F.over.left) hC hQ.1).hom.app (complexDual (PF.cotangentObject (dm F.scheme) bas)) =
      ρ.hom ≫ Ps.i ≫
        (bA (Fin.last (cnt(σ,u,idx))) ((uB.vcomp pr).vcomp (sm i.left)) ζ' ≫
          (dmDerivedPullbackCompIso (sm i.left) (uB.vcomp pr) (SDM Y.scheme) (SDM F.over.left) hQ.1).hom.app (complexDual Kc(PY,Y)) ≫
          (dmDerivedPullbackCompIso pr uB (SDM F.over.left) hC hQ.1).hom.app
            ((dmStackDerivedPullback (sm i.left) (SDM Y.scheme) (SDM F.over.left)).obj (complexDual Kc(PY,Y)))) ≫
        (dmStackDerivedPullback uB hC hQ.1).map ((dmStackDerivedPullback pr (SDM F.over.left) hC).map Rt.r))

include hℓ glued rankL μ₂ cI comm fam test hκa armQ in
set_option cleanup.letToHave false in
/-- The same total and arm families supply the trivial-character rank comparison
on every pointed test over the ordered part. -/
theorem bigJFixed_class_rank_data :
    ∀ {Q0 : StackOver base} (hQ0 : IsSeparatedDMFiniteType Q0) (_ : GeometricPoint Q0.X)
      (p₀ : StackOver.Hom Q0 U) (O : RelativeDmCotangentPresentation Q0.toBase)
      (u₀ : St Q0.X ⟶ St Wq(Q0))
      (_ : u₀.vcomp (actFst (G := Tor₁) Q0.toBase) = Q0.toBase.vcomp (schemeStackMap (MonObj.one (X := Tor₁)).left))
      (_ : u₀.vcomp (groupSchemeActionProjectionPseudofunctor Tor₁ Q0) = Pseudofunctor.StrongTrans.id (St Q0.X))
      (sQ : St Q0.X ⟶ St Wq(Q0))
      (_ : sQ.vcomp (actFst (G := Tor₁) Q0.toBase) = Q0.toBase.vcomp (schemeStackMap z₀.left))
      (hq : sQ.vcomp (groupSchemeActionProjectionPseudofunctor Tor₁ Q0) = Pseudofunctor.StrongTrans.id (St Q0.X)),
      let Z := complexDual Kc(PY,Y)
      let k := fun j => (Finset.univ.filter fun a => σ a = u j).card
      let xF : StackOver.Hom Q0 M(F,m+1,d) := atQ(atQ(p₀,inc),real(W,F,m+1,d,pc))
      let xA : ∀ j, StackOver.Hom Q0 M(Y,k j+1,β j) := fun j => atQ(atQ(p₀,inc),real(W,Y,k j+1,β j,pa j))
      let g : StackOver.Hom Q0 M(Y,h+1,total) := atQ(atQ(p₀,inc),real(W,Y,h+1,total,gl))
      let Tg := fun s : I(Q0,Y) => tg(Y,hQ0,Z,s)
      let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q0.X]) => derivedUnitAction (Z := Q0.X)
        (dmMonomialEndo (Q0.toBase.vcomp (schemeStackMap z₀.left)) ι) X
      (∀ {k : ℕ} {δ₁ : H₂(Y)} (g : StackOver.Hom Q0 M(Y,k,δ₁)),
        ∃ P : PrestableTheory Y k δ₁, (∃ Θ, bigJFixed_curve_recovery P.theory PY (Iso.refl Kc(PY,Y)) Θ) ∧
        ∀ μ : P.CurveModel, ∃ V, bigJFixed_section_loops
          (groupSchemeActionProjectionPseudofunctor Tor₁ Q0) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) aY ((actFst (G := Tor₁) Q0.toBase).vcomp (schemeStackMap tgt(cover))) g P V ∧
        ∀ ω, V ω →
        ∃ d w, bigJFixed_cartesian_orbit hQ0 Z ptY(z₀,cover) hW act α g P μ ω _ d w (Iso.refl _)) ∧
      ∃ (B₀ : D[Q0.X]) (BA : Fin (q+1) → D[Q0.X]) (d₀ : B₀ ⟶ B₀) (dA : ∀ j, BA j ⟶ BA j)
        (b₀ : ∀ l (s : I(Q0,Y)), Cell(Q0.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,i,l),s) →
          (B₀ ⟶ tg(Y,hQ0,Z,s)))
        (bA : ∀ j l (s : I(Q0,Y)),
          Cell(Q0.X,schemeStack Y.scheme;(xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,l),s) →
          (BA j ⟶ tg(Y,hQ0,Z,s)))
        (E₀ : Fin (m+1) → StackFiniteLocallyFreeModule Q0.X)
        (EA : ∀ j, Fin (k j+1) → StackFiniteLocallyFreeModule Q0.X)
        (rA : ∀ j, Fin (k j+1) → ∀ R : CommRingCat.{0}, (St Q0.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
        (Ar : ∀ j, BigJFixedBasedPiece (O.cotangentObject hQ0.1 (SDM base).isAlgebraicStack) (BA j)),
      bigJFixed_centre_orbit hQ0 Z ptY(z₀,cover) hW act α i xF B₀ d₀ b₀ ∧
      (∃ L : Fin (m+1) → StackFiniteLocallyFreeModule M(F,m+1,d).X,
        (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (L j) ≅ stableMapPsiPowerCotangentModule F (m+1) d
          (stableMapDMRealization_dm F (m+1) d).1
          (chosenStableMapMarkedCotangentPresentation F (m+1) d (stableMapDMRealization_dm F (m+1) d).1) j)) ∧
        (∀ j, E₀ j = stackFiniteLocallyFree_pullback xF.left (L j))) ∧
      (∀ j : Fin (q+1), ∃ (P : PrestableTheory Y (k j+1) (β j)) (μ : P.CurveModel)
        (V : Cell(Q0.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p) → Prop)
        (ω : Cell(Q0.X,P.B;(xA j).left.vcomp P.p,(xA j).left.vcomp P.p)),
        bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tor₁ Q0) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) aY ((actFst (G := Tor₁) Q0.toBase).vcomp (schemeStackMap tgt(cover))) (xA j) P V ∧ V ω ∧
        (∀ l, BigJFixedSurvivor ((xA j).left.vcomp P.p) ω μ.b l (EA j l) (rA j l)) ∧
        ∃ ew, bigJFixed_cartesian_orbit hQ0 Z ptY(z₀,cover) hW act α (xA j) P μ ω (BA j) (dA j) (bA j) ew ∧
          bigJFixed_based_model hQ0 PY (Iso.refl Kc(PY,Y)) P (xA j) ew ω (Ar j).t (Ar j).l (Ar j).ψ O (Ar j).p (Ar j).m) ∧
      (∀ j, rA j (Fin.last (k j)) = fun R a =>
        (Scheme.Γ.map (((Q0.toBase.vcomp (schemeStackMap z₀.left)).app
          ⟨op (Spec R)⟩).toFunctor.obj a).down.as.op) (splitTorusMonomial base (κa j (Fin.last (k j))))) ∧
      (∀ l x t, ((E₀ l).pullback x).rank t = 1) ∧
      (∀ j l x t, ((EA j l).pullback x).rank t = 1) ∧
      ∃ (P : PrestableTheory Y (h+1) total) (μ : P.CurveModel)
        (V₀ : Cell(Q0.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p) → Prop),
        bigJFixed_section_loops (groupSchemeActionProjectionPseudofunctor Tor₁ Q0) u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) aY ((actFst (G := Tor₁) Q0.toBase).vcomp (schemeStackMap tgt(cover))) g P V₀ ∧
      ∃ v, V₀ v ∧
      ∃ (A : D[Q0.X]) (x : A ⟶ A)
        (w : ∀ i (s : I(Q0,Y)), Cell(Q0.X,schemeStack Y.scheme;g.left.vcomp ev(Y,h+1,total,𝟙 Y.over,i),s) →
          (A ⟶ Tg s))
        (Ft : BigJFixedBasedPiece (O.cotangentObject hQ0.1 (SDM base).isAlgebraicStack) A) (ew : _),
      bigJFixed_cartesian_orbit hQ0 Z ptY(z₀,cover) hW act α g P μ v A x w ew ∧
      bigJFixed_based_model hQ0 PY (Iso.refl Kc(PY,Y)) P g ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m ∧
      ∃ (y : Ft.P ⟶ Ft.P), Ft.t ≫ y = Ft.l ≫ Ft.t ∧
      PerfectAmplitudeComplex Q0.X hQ0.1 Ft.P ∧
      (∃ K0 : (etaleLocallyPerfect Q0.X.toSchPseudofunctor).FullSubcategory,
        Nonempty (A ≅ (etaleDerivedModuleEquivalence Q0.X hQ0.1).functor.obj K0.obj.obj)) ∧
      ∃ (t : Fin (q+1) → I(Q0,Y))
        (_ : ∀ j, Cell(Q0.X,schemeStack Y.scheme;xF.left.vcomp ev(F,m+1,d,i,(u j).castSucc),t j))
        (_ : ∀ j, Cell(Q0.X,schemeStack Y.scheme;
          (xA j).left.vcomp ev(Y,k j+1,β j,𝟙 Y.over,Fin.last (k j)),t j))
        (e : ∀ j, Tg (t j) ⟶ Tg (t j)),
      (∀ j, bigJFixed_node_action hQ0.1 (SDM Y.scheme) hW proj[(T₁).X,Y] act
        (actFst (G := (T₁).X) YS(Y).toBase) (Q0.toBase.vcomp (schemeStackMap ptY(z₀,cover).left)) Z α (t j) (e j)) ∧
      (∀ j, Triangle.mk (Ar j).p (Ar j).t (Ar j).m ∈ distTriang D[Q0.X]) ∧
      ∃ (vi : ∀ j, (Ar j).P ⟶ (Ar j).P), (∀ j, (Ar j).t ≫ vi j = (Ar j).l ≫ (Ar j).t) ∧
      (∀ j, vi j ≫ (Ar j).m = (Ar j).m) ∧
      (∀ j, PerfectAmplitudeComplex Q0.X hQ0.1 (Ar j).P) ∧
      ∃ (Ya : Fin (q+1) → D[Q0.X]) (Ta : ∀ j, Retract (Ya j) (Ar j).P),
      (∀ j, bigJFixed_spectral_retract ((fun v : (Ar j).P ⟶ (Ar j).P => v ≫ v)^[2]
        (vi j - sI 0 (Ar j).P)) (Ta j)) ∧
      ∃ (Xt : D[Q0.X]) (Pt : Retract Xt Ft.P),
      bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (y - sI 0 Ft.P)) Pt ∧
      (∀ y₀ : GeometricPoint Q0.X, Rk(hQ0.1,y₀,Xt) = rk₀) ∧
      ∀ j (y₀ : GeometricPoint Q0.X), Rk(hQ0.1,y₀,(Ya j)) = rkA j := by
  intro Q0 hQ0 gp p₁ O u₀ hu hid sQ hs hq Z k xF xA g Tg sI
  refine ⟨@test Q0 hQ0 ⟨gp⟩ u₀ hu hid sQ hs hq, ?_⟩
  have cT := Bicategory.associator (B := SchPseudofunctor.{0}) p₁.left f₀.left ιf.left ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p₁.left comm.some ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) p₁.left inc.left ψ.left).symm
  obtain ⟨V₀,hV,v,hv,A,x,w,Ft,y,Y₀,Xt,Pf,Pt,⟨ew,orb,mod⟩,_,_,ht,_,hPt,perf,_,hp,rkT,_⟩ :=
    fam hQ0 atQ(p₁,inc) atQ(p₁,f₀) ⟨cT⟩ u₀ hu sQ hs hq O
  obtain ⟨E₀,hl,hc⟩ := bigJFixed_centre_lines xF
  obtain ⟨b₀,_,ho⟩ := bigJFixed_centre_explicit hQ0 Z ptY(z₀,cover) hW act α xF T₂ i μ₂ ℓ hℓ
  obtain ⟨t,L,R,e,he⟩ := bigJFixed_class_rank_nodes hQ0 Z ptY(z₀,cover) hW act α i u σ d β total W
    pc pa gl tag lift glued atQ(p₁,inc) ℓ hℓ
  let a : ∀ j, Hom Q0 (OnBase (Ba j)) := fun j => atQ(p₁,wa j)
  have c (j) := Bicategory.associator (B := SchPseudofunctor.{0}) p₁.left (wa j).left (incl j).left ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p₁.left (cI j).some ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) p₁.left inc.left
      (real(W,Y,k j+1,β j,pa j)).left).symm
  have arms := fun j => armQ j hQ0 (a j) u₀ hu sQ hs hq hid (xA j) (c j) O
    (a j).left (Pseudofunctor.StrongTrans.id _) (Pseudofunctor.StrongTrans.id _)
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) _).symm ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) _).symm) (κa j) (hκa j)
  choose BA dA bA Ar vi Ya Ca Ta ka Fs Ps ha using arms
  refine ⟨_,BA,_,dA,b₀,bA,E₀,_,_,Ar,ho,hl,fun j => (ha j).1,fun j => rfl,hc,?_,
    P,curveT,V₀,hV,v,hv,A,x,w,Ft,ew,orb,mod,y,ht.2.1,hPt,perf,t,L,R,e,he,
    fun j => (ha j).2.2.1,vi,fun j => (ha j).2.1.1,fun j => (ha j).2.1.2,
    fun j => (ha j).2.2.2.1,Ya,Ta,?_,Xt,Pt,hp,rkT,fun j => (ha j).2.2.2.2.2.2.2.2.1⟩
  · intro j l
    exact stackFiniteLocallyFree_pullback_rank _ _ 1
      (stackFiniteLocallyFree_pullback_rank _ _ 1
        (stackFiniteLocallyFree_pullback_rank _ _ 1 (rankL j l)))
  · intro j
    rw [show sI 0 (Ar j).P = 𝟙 _ from bigJFixed_character_zero _ _]
    exact (ha j).2.2.2.2.1

end HodgeAtoms.Stack
