module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_marked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_covers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_marked.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_glued_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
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
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "SDM" T:max =>
  schemeStack_isDeligneMumford T

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local instance_reducible] schemeStack
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
open CategoryTheory.Limits Opposite HodgeAtoms.BigJAssembly HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" => splitTorusOver base (ULift.{0} (Fin 1))
attribute [local instance] degreeStableMapProperty_isClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

open scoped MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "pt₀" => (⟨schemeStack base, 𝟙 (schemeStack base).toSchPseudofunctor⟩ : StackOver base)
open scoped ZeroObject
open CategoryTheory.Pretriangulated DerivedCategory
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M


local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p
local notation "atQ(" j "," p ")" =>
  @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _ j p

/-- The total based piece of a marked degree frame at the realized gluing on each test
over the component square, with its fixed obstruction triangle on a split cover. -/
theorem bigJFixed_frame_total
    (Y : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y.over]
    (hTor : IsSplitTorusOver T₁) (m : ℕ) (degA : H₂(Y))
    (z₀ : Over.mk (𝟙 base) ⟶ (Tor).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (cover τ δ : T₁ ⟶ T₁) (hτ : TauCeti.GroupScheme.IsIsogeny τ) (hc : τ ≫ δ = cover)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack) :
    let J := (T₁).X
    let ρ := (Iso₀).hom.hom.hom
    let pt := (z₀ ≫ ρ) ≫ cover.hom.hom
    let _ : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
    let aY := (schemeTargetAction T₁ Y.over).choose
    let Z := (groupSchemeActionProduct J YS(Y)).X
    let prY : St Z ⟶ St (schemeStack Y.scheme) := pr[J,YS(Y)]
    ∀ (hT : IsDeligneMumford Z)
      (act : St Z ⟶ St (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback prY (SDM Y.scheme) hT).obj (complexDual K))
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K) ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K)),
    bigJFixed_target_covers Y.over z₀ cover A₀ φ₀ a b →
    bigJFixed_target_point (SDM Y.scheme) hT prY act
      (actFst (G := J) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α a b →
    letI : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
    let k := m+1
    let U := stableMapEquivariantChowStack Y T₁ hTor k degA (𝟙 T₁)

    ∀ [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
      [IsFiltered (TorusReparametrizations T₁)]
      {F₀ : SmoothProjectiveComplexVariety} {i₀ : F₀.over ⟶ Y.over}
      {s₀ : ℕ} {e₀ : effectiveNumericalCurveClasses F₀.over.hom} {σ₀ : Fin m → Fin s₀}
      {d₁ : Fin s₀ → effectiveNumericalCurveClasses Y.over.hom}
      {C : Type} {useC : C → Prop} {valC : C → LaurentPolynomial ℂ}
      (fr : DegreeFrame Y hTor F₀ i₀ m degA e₀ σ₀ d₁ C useC valC)
      {N : ℕ} {basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ}
      {z : BorelCohomologyRing (ComplexPoint Y.over) ℂ}
      {idx₀ : Fin m → Fin N} {k₀ : Fin (m+1) → ℕ}
      (_ : fr.IsMarked basis z idx₀ k₀) (a₀ : C) (hg₀ : _)
      {X : FppfSliceStack base} (ψ : StackOver.Hom (OnBase X) fr.R.stackOver)
      (gl : X.val ⟶ (degreeStableMapProperty Y k degA).fullsubcategory)
      (_ : Nonempty Cell((OnBase X).X,U.toStackOver.X; ψ.left.vcomp fr.R.toOriginalOver.left,
        (StackOver.ofSliceMap X.property.1 U.stack.property.1 X.property.2 U.stack.property.2 gl).left)),
    let f := fr.f a₀ hg₀
    let G := Tor
    ∃ (P : PrestableTheory Y k degA) (curve : P.CurveModel) (rk₀ : ℤ),
    ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)

    (inc : StackOver.Hom Q (OnBase X)) (f₀ : StackOver.Hom Q f.Z)
    (_ : Nonempty Cell(Q.X,fr.R.stackOver.X; f₀.left.vcomp f.ι.left, inc.left.vcomp ψ.left))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X Q).X),
    u₀.vcomp (actFst (G := G.X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G.X)).left) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X Q).X),
    sQ ≫ₛ actFst (G := G.X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left →
    ∀ (hq : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor G.X Q = Pseudofunctor.StrongTrans.id (St Q.X))
    (O : RelativeDmCotangentPresentation Q.toBase),
    let x : StackOver.Hom Q M(Y,k,degA) := atQ(inc,real(X,Y,k,degA,gl))
    let tgt := actFst (G := G.X) Q.toBase ≫ₛ schemeStackMap (ρ.left ≫ cover.hom.hom.left)
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let sI := fun (i : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) X
    ∃ V₀, @bigJFixed_section_loops Y k degA Q _ pr[G.X,Q] u₀ sQ us J inferInstance aY tgt x P V₀ ∧
    ∃ v, V₀ v ∧
    ∃ (B : D[Q.X]) (s : B ⟶ B)
      (evs : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
        Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,degA,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (B ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)))
      (Ft : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)
      (y : Ft.P ⟶ Ft.P) (Y₀ X₀ : D[Q.X]) (Pf : Retract Y₀ B) (Pt : Retract X₀ Ft.P),
    (∃ ew, bigJFixed_cartesian_orbit hQ (complexDual K) pt hT act α x P curve v B s evs ew ∧
      bigJFixed_based_model hQ A₀ φ₀ P x ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m) ∧
    Triangle.mk Ft.p Ft.t Ft.m ∈ distTriang D[Q.X] ∧
    complexDualMap s ≫ Ft.ψ = Ft.ψ ≫ Ft.l ∧
    (Ft.p ≫ Ft.l = Ft.p ∧ Ft.t ≫ y = Ft.l ≫ Ft.t ∧ y ≫ Ft.m = Ft.m) ∧
    Epi ((homologyFunctor (DifferentialStackModules Q.X) 0).map Ft.t) ∧
    PerfectAmplitudeComplex Q.X hQ.1 Ft.P ∧
    (∃ K : (etaleLocallyPerfect Q.X.toSchPseudofunctor).FullSubcategory,
      Nonempty (B ≅ (etaleDerivedModuleEquivalence Q.X hQ.1).functor.obj K.obj.obj)) ∧
    bigJFixed_spectral_retract (s - sI 0 B) Pf ∧
    bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (y - sI 0 Ft.P)) Pt ∧
    (∀ q : GeometricPoint Q.X, Rk(hQ.1,q,X₀) = rk₀) ∧
    ∀ (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) f.Z.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) v)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) v)
      (Sp : SpaceRep f₀.left v)
      (_ : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk Sp.toBase))
      {D₀ : StackOver base} {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D₀ t)
      (q : StackOver.Hom Q D₀) (a : SmoothAtlas D₀.X.toSchPseudofunctor),
      let P₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := q.left) hQ.1 hD.1 a
      ∃ (p₁ : StackOver.Hom Q pt₀) (hf : p₁.left = q.left.vcomp D₀.toBase)
        (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := schemeStack base) p₁.left hQ.1 f.hA.1)
        (_ : BehrendFantechiConeWitness hQ f.hA p₁ E' f.r₁ f.r₀)
        (_ : StackCotangentTransitivityForComposite (X := Q.X) (B := D₀.X) (S := schemeStack base)
          q.left D₀.toBase hQ.1 hD.1 f.hA.1 P₀ (hf ▸ E'.presentation))
        (e₀ : (f₀.left ≫ (StackOver.Hom.mk' f.Z.toBase (fun _ _ => rfl) : StackOver.Hom f.Z pt₀).left :
            Q.X.toSchPseudofunctor ⟶ (schemeStack base).toSchPseudofunctor) ≅
          p₁.left ≫ (𝟙 (schemeStack base) : StackInGroupoids.Hom (schemeStack base) (schemeStack base))),
        f.H.IsBaseChangeCompatible E' f₀.left (𝟙 (schemeStack base)) e₀ ∧
        E'.presentation.base = schemeStackSmoothAtlas base ∧
        ∃ (β : (DerivedCategory.Q.obj E'.resolution : D[Q.X]) ⟶ complexDual Y₀)
          (δ : X₀ ⟶ (shiftFunctor D[Q.X] (1 : ℤ)).obj (DerivedCategory.Q.obj E'.resolution))
          (φ' : (DerivedCategory.Q.obj E'.resolution : D[Q.X]) ⟶ O.cotangentObject hQ.1 (SDM base).isAlgebraicStack),
          Triangle.mk β (complexDualMap Pf.r ≫ (Ft.ψ ≫ Ft.t) ≫ Pt.r) δ ∈ distTriang D[Q.X] ∧
          β ≫ complexDualMap Pf.r ≫ Ft.ψ = φ' ≫ Ft.p ∧
          δ ≫ (shiftFunctor D[Q.X] (1 : ℤ)).map φ' = Pt.i ≫ Ft.m ∧
          IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules Q.X) 0).map φ') ∧
          ∀ n : ℤ, n = -1 → Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules Q.X) n).map φ') := by

  conv => zeta
  intro hT act α a b cov hp _ _ _ F₀ i₀ s₀ e₀ σ₀ d₁ C useC valC fr N basis z idx₀ k₀ hm a₀ hg₀ X ψ gl cmpGl
  letI : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
  letI : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
  have data := (fr.isMarked_iff basis z idx₀ k₀).mp hm
  refine data.2.2.elim fun actS d => d.elim fun hs d => d.elim fun mu d =>
    d.elim fun E d => d.elim fun r₁ d => d.elim fun r₀ d => ?_
  refine d.2.2.2.elim fun xc ex => ex.elim fun coh ex => ex.elim fun summand ex => ?_
  refine (ex.2 a₀).elim fun proper ev => ev.elim fun U ev => ev.elim fun π ev =>
    ev.elim fun hcs ev => ev.elim fun he ev => ?_
  obtain ⟨emb,_,hemb⟩ := bigJFixed_weight_embedding τ hτ
  refine (bigJFixed_class_total Y hTor m degA z₀ hz cover τ δ hτ hc A₀ hK φ₀
    hT act α a b cov hp fr.R.toOriginalOver (fr.I (fr.num a₀)) actS hs mu E d.1
    (coh (fr.num a₀)) proper π hcs fr.coeff _ _ (ev.2 hg₀) emb hemb).elim fun P h =>
    h.elim fun curve h => h.elim fun rk₀ fam => ?_
  refine ⟨P,curve,rk₀,fun {Q} hQ inc f₀ comm u₀ hu sQ hsQ hq O => ?_⟩
  have transfer {Z Z' R : StackOver base} (j : StackOver.Hom Z R) (j' : StackOver.Hom Z' R)
      (hj : Z = Z' ∧ HEq j j') (g : StackOver.Hom Q Z)
      (v : StackInGroupoids.Hom Q.X R.X) (c : Nonempty Cell(Q.X,R.X; g.left.vcomp j.left,v)) :
      ∃ w : StackOver.Hom Q Z', HEq w g ∧ Nonempty Cell(Q.X,R.X; w.left.vcomp j'.left,v) := by
    obtain ⟨rfl,hj⟩ := hj
    cases eq_of_heq hj
    exact ⟨g,HEq.rfl,c⟩
  obtain ⟨w,hw,sq⟩ := transfer _ _ (fr.inc a₀ hg₀) f₀ _ comm
  have cl := bigJFixed_cap_glued_cell Y hTor (m+1) degA fr.R.toOriginalOver (fr.I (fr.num a₀))
    w (X := X) inc ψ gl sq.some cmpGl.some
  obtain ⟨V₀,hV,v,hv,B,s,evs,Ft,y,Y₀,X₀,Pf,Pd,orb,tri,h1,h2,h3,h4,h5,h6,h7,h8,fix⟩ :=
    fam hQ w u₀ hu sQ hsQ hq _ cl.some O
  exact ⟨V₀,hV,v,hv,B,s,evs,Ft,y,Y₀,X₀,Pf,Pd,orb,tri,h1,h2,h3,h4,h5,h6,h7,h8,fix f₀ hw⟩

end HodgeAtoms.Stack
