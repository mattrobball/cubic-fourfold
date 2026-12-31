module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_marked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_section_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_exchange
public section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)

open CategoryTheory.Limits DerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

open TauCeti.SheafOfModules (ringCatSheaf)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- Present the arm by the dual of fixed sections plus the moving domain
term. Its complement also realizes the marked domain splitting. -/
theorem bigJFixed_augmented_sections
    {X C : StackOver S₀} {c : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) [ConnectedSpace (StackPoints X.X)]
    (hB : SmoothAlgebraicStackOfDimension pt 0)
    (hC : SmoothAlgebraicStackOfDimension C c)
    {Y : StackOver S₀} (hY : IsDeligneMumford Y.X)
    (p : StackOver.Hom Y C) (g : StackOver.Hom X C)
    (τ : StackInGroupoids.Hom X.X Y.X)
    (hp : Y.toBase = p.left.vcomp C.toBase)
    (R : RelativePerfectObstructionTheory (X := Y.X) (Y := C.X) p.left hY hC.1)
    (J : RelativeDmCotangentPresentation Y.toBase)
    (U : StackCotangentTransitivityForComposite p.left C.toBase hY hC.1 hB.1 R.presentation (hp ▸ J))
    (A : StableMapAbsoluteObstructionTheory p.left C.toBase Y.toBase hp hY hC.1 hB.1 R J U)
    (hj : J.base = schemeStackSmoothAtlas S₀)
    {M : D[Y.X]} (hm : PerfectAmplitudeComplex Y.X hY M)
    (e : M ≅ A.homotopyFiber.fiber)
    (r : M ⟶ J.cotangentObject hY hB.1)
    (hr : HEq r (e.hom ≫ A.morphism))
    (d : (τ ≫ p.left : X.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅
      g.left ≫ 𝟙 C.X.toSchPseudofunctor)
    (w : (τ ≫ Y.toBase : X.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      (g.left.vcomp C.toBase) ≫ 𝟙 (schemeStack S₀).toSchPseudofunctor)
    (V₀ : rationalChowGroup X.X (0 + (r₀ : ℤ) - r₁)) :
    let z : StackOver.Hom X pt := Over.homMk (g.left.vcomp C.toBase) ((Category.comp_id _).trans (Over.w g))
    let H := dmStackDerivedPullback τ hY hX.1
    let o := H.map (e.hom ≫ A.homotopyFiber.inclusion)
    ∀ (V G : D[X.X]) (Θ : H.obj (Q.obj R.resolution) ≅ complexDual V)
      (P : Retract G (H.obj (Q.obj R.resolution))) (π : H.obj M ⟶ H.obj M)
      (a : H.obj (Q.obj R.resolution) ⟶ H.obj (Q.obj R.resolution)) (t : V ⟶ V)
      (σ : SheafOfModules.unit (ringCatSheaf Ret[X.X]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[X.X])),
      (∃ K : (etaleLocallyPerfect X.X.toSchPseudofunctor).FullSubcategory,
        Nonempty (V ≅ (etaleDerivedModuleEquivalence X.X hX.1).functor.obj K.obj.obj)) →
      bigJFixed_spectral_retract (a - derivedUnitAction (Z := X.X) σ _) P →
      a ≫ Θ.hom = Θ.hom ≫ complexDualMap t →
      o ≫ P.r ≫ P.i = π ≫ o →
      (∀ K : RelativeDmCotangentPresentation (g.left.vcomp C.toBase),
        ∃ (E : RelativePerfectObstructionTheory (X := X.X) (Y := schemeStack S₀) z.left hX.1 hB.1)
          (HE : BehrendFantechiConeWitness hX hB z E r₁ r₀)
          (P : Retract (Q.obj E.resolution) (H.obj M)),
          E.presentation = K ∧
          behrendFantechiVirtualClass hX hB z E HE = V₀ ∧
          P.r ≫ P.i = π ∧
          let φ := H.map r ≫ (RelativeDmCotangentDescent hY hX.1 hB.1 hB.1 Y.toBase
            (g.left.vcomp C.toBase) τ (𝟙 _) w J E.presentation).val
          E.morphism = P.i ≫ φ ∧ P.r ≫ P.i ≫ φ = φ) →
      ∃ S : Retract (complexDual G) V,
        bigJFixed_spectral_retract (t - derivedUnitAction (Z := X.X) σ V) S ∧
      ∃ (F : RelativeDmCotangentPresentation (X := X.X) (S := C.X) g.left)
        (K : RelativeDmCotangentPresentation (g.left.vcomp C.toBase))
        (T : StackCotangentTransitivityForComposite g.left C.toBase hX.1 hC.1 hB.1 F K)
        (Z : D[X.X]) (N : Retract Z (T.pullback⟦(1 : ℤ)⟧))
        (B : D[X.X]) (j : Z ⊞ B ≅ T.pullback⟦(1 : ℤ)⟧)
        (v : B ⟶ F.cotangentObject hX.1 hC.1)
        (R' : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
        (k : Q.obj R'.resolution ≅ complexDual (complexDual G) ⊞ B) (s₁ s₀ : ℕ)
        (D : BehrendFantechiConeWitness hX hC g R' s₁ s₀)
        (eq : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁),
        K.base = schemeStackSmoothAtlas S₀ ∧
        biprod.inl ≫ j.hom = N.i ∧ j.inv ≫ biprod.fst = N.r ∧
        v ≫ T.transitivity = biprod.inr ≫ j.hom ∧
        R'.presentation = F ∧
        let α := H.map R.morphism ≫
          (RelativeDmCotangentDescent hY hX.1 hC.1 hC.1 p.left g.left τ (𝟙 _) d R.presentation F).val
        HEq R'.morphism (k.hom ≫ biprod.desc ((complexDualMap S.r ≫ Θ.inv) ≫ α) v) ∧
        rationalChowReindex (X := X.X) eq (behrendFantechiVirtualClass hX hC g R' D) = V₀ ∧
        ∀ (W I : D[X.X]) (b : H.obj (Q.obj R.resolution) ⟶ W)
          (δ : W ⟶ (H.obj M)⟦(1 : ℤ)⟧) (N' : Retract I W),
          Triangle.mk o b δ ∈ distTriang _ →
          b ≫ N'.r ≫ N'.i = P.r ≫ P.i ≫ b →
          δ ≫ π⟦(1 : ℤ)⟧' = N'.r ≫ N'.i ≫ δ →
          ∀ (W' : D[X.X]) (l : W ≅ W') (P' : Retract I W'),
            IsIso (N'.i ≫ l.hom ≫ P'.r) →
            ∃ k' : I ⊞ B ≅ W', biprod.inl ≫ k'.hom = P'.i ∧ k'.inv ≫ biprod.fst = P'.r := by
  intro z H o V G Θ P π a t σ perf hP ht ho fixed
  obtain ⟨S,L,hS,hi,_,he⟩ := bigJFixed_arm_section_projector hX.1 perf Θ P a t σ hP ht
  have ha : o ≫ L.r ≫ L.i = π ≫ o := (congrArg (fun f => o ≫ f) he).trans ho
  obtain ⟨F,K,T,Z,N,B,j,v,R',k,s₁,s₀,D',eq,hk,hj,hj',hv,hf,hm',vc,all⟩ :=
    bigJFixed_augmented_marked hX hB hC hY p g τ hp R J U A hj hm e r hr d w V₀ _ L π ha fixed
  refine ⟨S,hS,F,K,T,Z,N,B,j,v,R',k,s₁,s₀,D',eq,hk,hj,hj',hv,hf,?_,vc,?_⟩
  · rw [← hi]
    exact hm'
  · intro W I b δ N' full hb hd W' l P' ii
    have hb := hb.trans ((Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ b) he.symm).trans (Category.assoc _ _ _)))
    obtain ⟨k',ik,_⟩ := all W I b δ N' full hb hd
    refine bigJFixed_domain_exchange P' (k' ≪≫ l) ?_
    rw [Iso.trans_hom,← Category.assoc,← Category.assoc,ik,Category.assoc]
    exact ii

end HodgeAtoms.Stack
