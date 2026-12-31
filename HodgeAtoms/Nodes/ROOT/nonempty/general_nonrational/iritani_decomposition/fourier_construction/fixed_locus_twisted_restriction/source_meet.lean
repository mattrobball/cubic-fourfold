module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_source_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_amb_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_centre_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_sum
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
/-- Derived pullback along a map of Deligne–Mumford stacks. -/
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY

attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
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

seal stableMapDMRealization in
/-- **The source arrow on the actual series.** For a based series on the
proper test stack whose centre comes from a relabelled curve over the
target, over a product of the base of the centre with a base of the arms,
with the weight data at the trivial character and the fixed triangle with
its fixed absolute comparison map, there is one arrow from the dual
sections of the glued family to the cotangent complex of the test stack
over the product that gives the source comparison on the ordered open part
and, along the restriction to the centre and each evaluation of the centre,
is the cotangent descent map of the target along that evaluation. -/
theorem Stack.bigJFixed_source_meet
    {P B D : StackOver S₀} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D) (g : StackInGroupoids.Hom B.X P.X)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
    {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
    (m₁ m₀ : ℕ) (q : StackOver.Hom B D) (P₀ : RelativeDmCotangentPresentation q.left)
    (M' : D[P.X]) {Y₀ U : D[B.X]} (Pf : Retract Y₀ U)
    (hq : q.left = g.vcomp k.left)
    (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
    (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
    (HE : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
    (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
      q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
    (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
    (comp : F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀)
    -- the reference presentation, the pieces and the series
    (H : RelativeDmCotangentPresentation B.toBase)
    {n : ℕ} {I : Type*} (Bi : Fin (n + 1) → D[B.X])
    (Dp : ∀ i, BigJFixedBasedPiece (H.cotangentObject hB.1 (SDM S₀).isAlgebraicStack) (Bi i))
    (Ft : BigJFixedBasedPiece (H.cotangentObject hB.1 (SDM S₀).isAlgebraicStack) U)
    (sI : I → ∀ X : D[B.X], X ⟶ X) (Lc : Fin n → I → D[B.X]) (res : ∀ i, U ⟶ Bi i)
    (pr : dmFiniteTypeProperStacks.IsProperStack B)
    (hser : bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack B) Bi (Dp 0)
      (fun j => Dp j.succ) Ft sI Lc res)
    -- the trivial character
    (ι₀ : I) (hs : ∀ {X Y : D[B.X]} (f : X ⟶ Y), sI ι₀ X ≫ f = f ≫ sI ι₀ Y)
    (hone : ∀ X : D[B.X], sI ι₀ X = 𝟙 X)
    -- the triangle of the total piece
    (hm : Triangle.mk Ft.p Ft.t Ft.m ∈ distTriang _)
    -- the centre: a relabelled curve over the target
    {Yv Fv : SmoothProjectiveComplexVariety}
    (AY : RelativeDmCotangentPresentation (schemeStackMap Yv.structureMap))
    {KY : D[schemeStack Yv.scheme]}
    (φY : KY ≅ AY.cotangentObject (SDM Yv.scheme) (SDM S₀).isAlgebraicStack)
    {mc : ℕ} {βc : H₂(Fv)} (iv : Fv.over ⟶ Yv.over) (xc : StackOver.Hom B M(Fv,mc,βc))
    (bc : ∀ j (s : I(B,Yv)),
      Cell(B.X,schemeStack Yv.scheme;xc.left.vcomp ev(Fv,mc,βc,iv,j),s) →
        (Bi 0 ⟶ tg(Yv,hB,complexDual KY,s)))
    (horig : bigJFixed_series_origin hB AY φY iv xc bc H (Dp 0))
    -- the product: the base of the centre and the base of the arms
    (T₂ : PrestableTheory Fv mc βc) (μ₂ : T₂.CurveModel)
    {b : ℤ} {Ab : StackOver S₀} (hAb : SmoothAlgebraicStackOfDimension Ab b)
    (dim : t = b + ((mc : ℤ) - 3))
    (vc : StackOver.Hom D Ab) (uc₂ : StackOver.Hom D T₂.base)
    (cart₂ : IsTwoCartesian vc.left uc₂.left Ab.toBase T₂.base.toBase)
    (sq : Nonempty (Cell(B.X,T₂.B;xc.left.vcomp T₂.p,q.left.vcomp uc₂.left)))
    (Jc : RelativeDmCotangentPresentation ((q.left : St B.X ⟶ St D.X) ≫ D.toBase))
    (Vc : StackCotangentTransitivityForComposite (q.left : St B.X ⟶ St D.X) D.toBase hB.1 hD.1
      (SDM S₀).isAlgebraicStack P₀ Jc)
    (hJc : Jc.base = schemeStackSmoothAtlas _)
    (arm : bigJFixed_based_domain (Q := B) (B := Ab) hB.1 (SDM S₀).isAlgebraicStack H hAb.1
      ((q.left : St B.X ⟶ St D.X) ≫ vc.left) (biproduct.desc fun j : Fin n => (Dp j.succ).m))
    -- the weights of the comb at the trivial character
    {ι : Type*} (r : ι → D[B.X] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hB.1 (r x))
    (detect : ∀ A : DifferentialStackModules B.X, Vec[B.X] A →
      (∀ x, r x ((shiftFunctor D[B.X] (1 : ℤ)).obj
        ((DerivedCategory.singleFunctor (DifferentialStackModules B.X) 0).obj A)) = 0) → IsZero A)
    (tri : ∀ i, Triangle.mk (Dp i).p (Dp i).t (Dp i).m ∈ distTriang D[B.X])
    (u : Ft.P ⟶ Ft.P) (hu : Ft.t ≫ u = Ft.l ≫ Ft.t)
    (vi : ∀ i, (Dp i).P ⟶ (Dp i).P) (hvi : ∀ i, (Dp i).t ≫ vi i = (Dp i).l ≫ (Dp i).t)
    (hvm : ∀ i, vi i ≫ (Dp i).m = (Dp i).m)
    (hH : ∀ i, Epi ((homologyFunctor (DifferentialStackModules B.X) 0).map (Dp i).t))
    (hPt : PerfectAmplitudeComplex B.X hB.1 Ft.P)
    (hY : PerfectAmplitudeComplex B.X hB.1 (⨁ fun i => (Dp i).P))
    (hl : ∀ A ∈ (List.ofFn fun j => Lc j ι₀).reverse, ∃ M : DifferentialStackModules B.X,
      Vec[B.X] M ∧ Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (hL : ∀ A ∈ (List.ofFn fun j => Lc j ι₀).reverse, IsZero A)
    (kc : ℕ) {X : D[B.X]} (Pt' : Retract X Ft.P) (Yi : Fin (n + 1) → D[B.X])
    (Ti : ∀ i, Retract (Yi i) (Dp i).P)
    (hp : bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[kc] (u - sI ι₀ Ft.P)) Pt')
    (hti : ∀ i, bigJFixed_spectral_retract
      ((fun v : (Dp i).P ⟶ (Dp i).P => v ≫ v)^[kc] (vi i - sI ι₀ (Dp i).P)) (Ti i))
    (hr : ∀ x, r x X = (((List.ofFn fun j => Lc j ι₀).reverse).map (r x)).sum + r x (⨁ Yi))
    (hT₀ : (Ti 0).r ≫ (Ti 0).i = 𝟙 (Dp 0).P)
    -- the raw operator on the sections; the loop and the operator fix the triangle
    (xU : U ⟶ U) (hψl : complexDualMap xU ≫ Ft.ψ = Ft.ψ ≫ Ft.l) (hpl : Ft.p ≫ Ft.l = Ft.p)
    (hum : u ≫ Ft.m = Ft.m)
    (hPf : bigJFixed_spectral_retract (xU - sI ι₀ U) Pf)
    (j : (⨁ Yi) ⊞ (pull(g,hP.1,hB.1)).obj M' ≅ ⨁ fun i => (Dp i).P)
    (hjl : biprod.inl ≫ j.hom = biproduct.map fun i => (Ti i).i)
    -- the fixed triangle and the fixed absolute comparison map
    {Af : D[B.X]} (eA : Af ≅ DerivedCategory.Q.obj F.resolution)
    {α : Af ⟶ complexDual Y₀} {δf : X ⟶ Af⟦(1 : ℤ)⟧}
    (fix : Triangle.mk α (complexDualMap Pf.r ≫ (Ft.ψ ≫ Ft.t) ≫ Pt'.r) δf ∈ distTriang _)
    (φf : Af ⟶ H.cotangentObject hB.1 (SDM S₀).isAlgebraicStack)
    (hφ₁ : α ≫ complexDualMap Pf.r ≫ Ft.ψ = φf ≫ Ft.p)
    (hφ₂ : δf ≫ φf⟦(1 : ℤ)⟧' = Pt'.i ≫ Ft.m)
    (h₀ : IsIso ((homologyFunctor _ 0).map φf))
    (h₁ : Epi ((homologyFunctor _ (-1)).map φf))
    (hz : IsZero ((homologyFunctor _ 1).obj (DerivedCategory.Q.obj F.resolution))) :
    ∃ Ψ : complexDual U ⟶ P₀.cotangentObject hB.1 hD.1,
      BigJAssembly.SourceNormalization hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ M' Pf Ψ ∧
      ∀ (jm : Fin mc) (s : I(B,Yv))
        (η : Cell(B.X,schemeStack Yv.scheme;xc.left.vcomp ev(Fv,mc,βc,iv,jm),s))
        (d : St D.X ⟶ St (schemeStack S₀)) (_ : Cell(D.X,schemeStack S₀;D.toBase,d))
        (dt : Cell(B.X,schemeStack S₀;s.vcomp (schemeStackMap Yv.structureMap),q.left.vcomp d)),
        pullbackToDual hB.1 (SDM Yv.scheme) s KY ≫ complexDualMap (res 0 ≫ bc jm s η) ≫ Ψ =
          (dmStackDerivedPullback s (SDM Yv.scheme) hB.1).map φY.hom ≫
            (RelativeDmCotangentDescent (SDM Yv.scheme) hB.1 (SDM S₀).isAlgebraicStack hD.1
              (schemeStackMap Yv.structureMap) q.left s d dt AY P₀).val := by
  obtain ⟨k', δ, gc, Pp, μ, ρ, uu, hb, ht, hmk, L, Fp, Tc, ac, jj, hFp, -, -, ⟨e0, d0, hpc, -⟩,
    hamb⟩ := bigJFixed_series_amb_origin hB AY φY iv xc bc H (Dp 0) horig
  obtain ⟨uc, cart, ⟨ec⟩⟩ := bigJFixed_series_centre_base iv gc xc Pp T₂ μ μ₂ ρ uu hb ht hmk q vc
    uc₂ cart₂ sq
  have hk : k' = mc := Fin.equiv_iff_eq.1 ⟨ρ⟩
  have hw : (q.left : St B.X ⟶ St D.X) ≫ D.toBase = B.toBase := Over.w q
  have huc : (uc.left : St D.X ⟶ St Pp.base.X) ≫ Pp.base.toBase = D.toBase := Over.w uc
  obtain ⟨T, hTr, -, hT⟩ := bigJFixed_spectral_sum_natural (fun i => (Dp i).P) Yi (sI ι₀) @hs vi
    kc Ti hti
  obtain ⟨Ψ, hΨ, hamb'⟩ := Stack.bigJFixed_based_source_fixed hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀
    q P₀ M' Pf hq p hf F HE Tr e₀ comp (SDM S₀).isAlgebraicStack H
    (dmFiniteTypeProperStacks.IsProperStack B) Bi (fun i => (Dp i).P) (fun i => (Dp i).G)
    (fun i => (Dp i).t) (fun i => (Dp i).l) (fun i => (Dp i).ψ) (fun i => (Dp i).p)
    (fun i => (Dp i).m) Ft.p Ft.t Ft.l Ft.ψ sI Lc res
    ((bigJFixed_based_series_iff ..).1 hser Dp rfl (fun _ => rfl)) pr ι₀ @hs hone hm pr
    Pp.theory.hB_dim hAb (by rw [hk]; exact dim) uc vc cart (gc.left.vcomp Pp.p)
    ((q.left : St B.X ⟶ St D.X) ≫ vc.left) ec
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _) L Fp Jc Tc Vc hFp hJc e0
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _ ≪≫ eqToIso hw.symm)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _ ≪≫ eqToIso hw ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) _).symm) ac hpc arm
    r laws detect tri u hu vi hvi hvm hH hPt hY hl hL kc Pt' Yi Ti T hTr hp hT hr hT₀
    xU hψl hpl hum hPf j hjl eA fix φf hφ₁ hφ₂ h₀ h₁ hz
  refine ⟨Ψ, hΨ, fun jm s η d θ dt => ?_⟩
  have h := hamb' (𝟙 U) (pullbackToDual hB.1 (SDM Yv.scheme) s KY) (bc jm s η) _
    (hamb q uc ec hD.1 P₀ d (eqToIso huc ≪≫ θ) jm s η dt)
  have e : biprod.lift (𝟙 U) (res 0) ≫ biprod.snd ≫ bc jm s η = res 0 ≫ bc jm s η :=
    biprod.lift_snd_assoc _ _ _
  exact (congrArg (fun z => pullbackToDual hB.1 (SDM Yv.scheme) s KY ≫ complexDualMap z ≫ Ψ)
    e).symm.trans h

end HodgeAtoms
