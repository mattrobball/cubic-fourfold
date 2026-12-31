module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_presentations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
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

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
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
variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    (T : Grp (Over base)) [Flat T.X.hom]
    {W : StackOver base} (hQ : IsSeparatedDMFiniteType W) (x : StackOver.Hom W M(Y,k,Δ))
    {p' : St M(Y,k,Δ).X ⟶ St P.B} {ψ : (show St M(Y,k,Δ).X ⟶ St P.B from P.p) ≅ p'}
    {actM : DmStackGroupAction (G := T.X) M(Y,k,Δ).X M(Y,k,Δ).toBase}
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {hi : actM.smul.vcomp p' = (pr[T.X,M(Y,k,Δ)]).vcomp p'}
    (K₀ : TwoFiberProductActionPackage (M := M(Y,k,Δ)) (B := P.B) (C := P.C) P.p p' P.q ψ actM hi)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M(Y,k,Δ)).X)
    (hW : IsDeligneMumford (tripDom (G := T.X) M(Y,k,Δ).toBase))
    (mF : EquivariantDmStackMorphism Us(P.p,P.q) (schemeStack Y.scheme) (fst(P.p,P.q).vcomp M(Y,k,Δ).toBase)
      (schemeStackMap Y.structureMap) P.theory.F K₀.action actY)
    (dE : EquivariantActionGroupoidDescent base T.X P.theory.hM actM (DerivedCategory.Q.obj P.theory.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM hW P.theory K₀.projection mF dE)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (s₀ : DmStackGroupAction (G := T.X) Base(base).X Base(base).toBase)
    (hs₀ : s₀.smul = pr[T.X,Base(base)])
    (p₀ : EquivariantDmStackMorphism (schemeStack Y.scheme) Base(base).X (schemeStackMap Y.structureMap) Base(base).toBase
      (schemeStackMap Y.structureMap) actY s₀)
    (P₀ : RelativeDmCotangentPresentation p₀.onProduct)
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hGY : IsDeligneMumford (groupSchemeActionProduct T.X ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X Base(base)).X)

    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K) ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K))

include K₀ hGM hW mF dE src A₀ s₀ hs₀ p₀ P₀ hK φ₀ hGY hGS in
seal stableMapDMRealization in
/-- The actual point operator is dual to a common marked orbit, with evaluation
at the same sections that occur in the cotangent comparison. -/
theorem bigJFixed_marked_actual :
    let Z : StackOver base := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let pZ : St (groupSchemeActionProduct T.X Z).X ⟶ St (schemeStack Y.scheme) := pr[T.X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y.scheme) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y.scheme) hGY
    let lin : PY.obj K ≅ AY.obj K := PY.mapIso φ₀ ≪≫ dmCotangentTorusLinearization
      (X := Z) (Y := Base(base)) (G := T.X) (f := schemeStackMap Y.structureMap) (actX := actY) (actY := s₀)
      p₀ (SDM Y.scheme) (SDM base).isAlgebraicStack hGY hGS A₀ P₀ inferInstance ≪≫ AY.mapIso φ₀.symm
    ∀ β : AY.obj (complexDual K) ⟶ PY.obj (complexDual K),
      β ≫ dualPullback (SDM Y.scheme) hGY pZ K = dualPullback (SDM Y.scheme) hGY actY.smul K ≫ complexDualMap lin.hom →
    ∀ (j : St W.X ⟶ St (groupSchemeActionProduct T.X M(Y,k,Δ)).X)
      (ep : j ≫ pr[T.X,M(Y,k,Δ)] ≅ x.left) (ea : j ≫ actM.smul ≅ x.left)
      (z : Over.mk (𝟙 base) ⟶ T.X),
      j.vcomp (actFst (G := T.X) M(Y,k,Δ).toBase) = W.toBase.vcomp (schemeStackMap z.left) →
    let pM : St (groupSchemeActionProduct T.X M(Y,k,Δ)).X ⟶ St M(Y,k,Δ).X := pr[T.X,M(Y,k,Δ)]
    let u := whiskerLeftIso pM ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso actM.smul ψ.symm

    ∀ (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
      bigJFixed_domain_loop P.p pM actM.smul u j x.left ep ea (x.left.vcomp P.p)
        (𝟙 (St P.B)) (ρ_ _).symm v →
      bigJFixed_target_point (SDM Y.scheme) hGY pZ actY.smul
        (actFst (G := T.X) Z.toBase) (Z.toBase.vcomp (schemeStackMap z.left)) (complexDual K) β a b →
      bigJFixed_target_point (SDM Y.scheme) hT pr[G,YS(Y)] act
        (actFst (G := G) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α a b →
    let U := Us(P.p,P.q)
    let π : St U ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
    let ρ : St U ⟶ St P.C := snd(P.p,P.q)
    let eComm := twoFibreProductComm.{0,1} P.p P.q
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap Y.structureMap) (SDM Y.scheme) (SDM base).isAlgebraicStack P.theory.aS
    let φY := φ₀ ≪≫ dmCotangentIdentitySquareIso (SDM Y.scheme) (SDM base).isAlgebraicStack (schemeStackMap Y.structureMap) A₀ A
    let L := dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU
    let V := L.obj (complexDual K)
    let N := (R*(π,P.theory.hM,P.theory.hU)).obj V
    let E := DerivedCategory.Q.obj P.theory.pot.resolution
    let H := dmStackDerivedPullback x.left P.theory.hM hQ.1
    let J := dmStackDerivedPullback j hGM hQ.1
    let l := dmEtaleDerivedTriangleComparison pM j x.left ep hGM P.theory.hM hQ.1
    let r := dmEtaleDerivedTriangleComparison actM.smul j x.left ea hGM P.theory.hM hQ.1
    ∃ (s : (dmStackDerivedPullback actM.smul P.theory.hM hGM).obj N ⟶
        (dmStackDerivedPullback pM P.theory.hM hGM).obj N)
      (Θ : E ≅ complexDual N)
      (i : H.obj (complexDual N) ≅ complexDual (H.obj N)),
      i.hom = dualPullback P.theory.hM hQ.1 x.left N ∧
      (l.inv.app E ≫ J.map dE.descentIso.hom ≫ r.hom.app E) ≫ (H.mapIso Θ ≪≫ i).hom =
        (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap (r.inv.app N ≫ J.map s ≫ l.hom.app N) ∧
      (∀ (s : StackInGroupoids.Hom M(Y,k,Δ).X U)
        (c : Cell(M(Y,k,Δ).X, M(Y,k,Δ).X; Pseudofunctor.StrongTrans.id M(Y,k,Δ).X.toSchPseudofunctor, s.vcomp π))
        (r : StackInGroupoids.Hom P.B P.C)
        (b : Cell(P.B, P.B; Pseudofunctor.StrongTrans.id P.B.toSchPseudofunctor, r.vcomp P.q))
        (a : Cell(M(Y,k,Δ).X, P.C; s.vcomp ρ, P.p.vcomp r))
        (_ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c P.p ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) s π P.p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s eComm ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ P.q).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a P.q ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) P.p r P.q =
          Bicategory.leftUnitor (B := SchPseudofunctor.{0}) P.p ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) P.p).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) P.p b)
        {t : StackInGroupoids.Hom M(Y,k,Δ).X (schemeStack Y.scheme)} (ε : Cell(M(Y,k,Δ).X, schemeStack Y.scheme; s.vcomp P.theory.F, t))
        (dt : Cell(M(Y,k,Δ).X, schemeStack base; t.vcomp (schemeStackMap Y.structureMap), P.p.vcomp P.theory.b)),
        pullbackToDual P.theory.hM (SDM Y.scheme) t K ≫
            complexDualMap (mapValue P.theory.hM P.theory.hU (SDM Y.scheme) π P.theory.F s c ε (complexDual K)) ≫ Θ.inv ≫ P.theory.pot.morphism =
          (dmStackDerivedPullback t (SDM Y.scheme) P.theory.hM).map φY.hom ≫
            (RelativeDmCotangentDescent (SDM Y.scheme) P.theory.hM (SDM base).isAlgebraicStack P.theory.hB (schemeStackMap Y.structureMap) P.p t P.theory.b dt A P.theory.pot.presentation).val) ∧
    ∃ w : ∀ (j : Fin k) (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme)),
        Cell(W.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          ((H.obj N) ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)),
      bigJFixed_model_marks hQ (complexDual K) (𝟙 Y.over) x (H.obj N) w P μ P.theory.F (Iso.refl _) ∧
      bigJFixed_marked_orbit hQ (complexDual K) pt hT act α x P μ v (H.obj N)
        (r.inv.app N ≫ J.map s ≫ l.hom.app N) w ∧
      ∀ j : Fin k,
      let y := value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))
      ∃ (r : StackInGroupoids.Hom P.B P.C)
        (b : Cell(P.B,P.B; Pseudofunctor.StrongTrans.id P.B.toSchPseudofunctor, r.vcomp P.q)),
      let s := pulledCurveSection P.p r b
      let c := pulledCurveSection_over P.p r b
      ∃ η : Cell(M(Y,k,Δ).X,schemeStack Y.scheme; s.vcomp P.theory.F,y),
        (∀ (S : Scheme.{0}) (w : M(Y,k,Δ).X.toSchPseudofunctor.obj ⟨op S⟩),
          μ.point P.p S (fib[s,⟨op S⟩].obj w) ≫
            μ.familyMap (fib[P.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app w)) =
          (μ.family (fib[P.p,⟨op S⟩].obj w)).marking j) ∧
        ∀ (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme))
          (ζ : Cell(W.X,schemeStack Y.scheme; x.left.vcomp y,t)),
        w j t ζ = H.map (mapValue P.theory.hM P.theory.hU (SDM Y.scheme) π P.theory.F s c η (complexDual K)) ≫
          ((dmDerivedPullbackCompIso y x.left (SDM Y.scheme) P.theory.hM hQ.1).symm ≪≫
            dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app (complexDual K) := by

  intro Z pZ PY AY lin β hb j ep ea z hj pM u v hv hz hp U π ρ eComm A φY L V N E H J l r
  have pres := bigJFixed_marked_presentations T K₀ hGM hW P.theory (bigJFixed_universal_nodal P)
    mF dE src A₀ s₀ hs₀ p₀ P₀ hK φ₀ hGY hGS β hb hQ.1 j x.left ep ea z hj
  obtain ⟨s,Θ,i,hi',ht,mark,all⟩ := pres
  obtain ⟨w,hm,hw⟩ := bigJFixed_actual_values hQ (complexDual K) x P μ
  refine ⟨s,Θ,i,hi',ht,mark,w,hm,?_,hw⟩
  refine bigJFixed_actual_orbit hQ (complexDual K) pt hT act α x P μ v (H.obj N)
    _ w z hGY actY.smul β a b hz hp (Iso.refl _) hm ?_
  intro D q γ c η hc
  exact all q γ c η (bigJFixed_actual_loop _ _ _ _ _ _ _ _ _ hv q γ c η hc)

end HodgeAtoms.Stack
