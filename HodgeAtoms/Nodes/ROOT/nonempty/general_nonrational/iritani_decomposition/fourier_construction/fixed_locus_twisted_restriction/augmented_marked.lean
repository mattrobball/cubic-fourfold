module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_triangle_projector
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.globalTwoTermPresentation_of_pulledBack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_exchange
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

/-- The augmented arm has its original cycle. The same moving object
also splits off any marked completion of the restricted absolute
triangle with compatible fixed projectors. -/
theorem bigJFixed_augmented_marked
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
    ∀ (G : D[X.X]) (L : Retract G (H.obj (Q.obj R.resolution))) (π : H.obj M ⟶ H.obj M),
      o ≫ L.r ≫ L.i = π ≫ o →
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
      ∃ (F : RelativeDmCotangentPresentation (X := X.X) (S := C.X) g.left)
        (K : RelativeDmCotangentPresentation (g.left.vcomp C.toBase))
        (T : StackCotangentTransitivityForComposite g.left C.toBase hX.1 hC.1 hB.1 F K)
        (Z : D[X.X]) (N : Retract Z (T.pullback⟦(1 : ℤ)⟧))
        (B : D[X.X]) (j : Z ⊞ B ≅ T.pullback⟦(1 : ℤ)⟧)
        (v : B ⟶ F.cotangentObject hX.1 hC.1)
        (R' : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
        (k : Q.obj R'.resolution ≅ G ⊞ B) (s₁ s₀ : ℕ)
        (D : BehrendFantechiConeWitness hX hC g R' s₁ s₀)
        (eq : c + (s₀ : ℤ) - s₁ = 0 + (r₀ : ℤ) - r₁),
        K.base = schemeStackSmoothAtlas S₀ ∧
        biprod.inl ≫ j.hom = N.i ∧ j.inv ≫ biprod.fst = N.r ∧
        v ≫ T.transitivity = biprod.inr ≫ j.hom ∧
        R'.presentation = F ∧
        let α := H.map R.morphism ≫
          (RelativeDmCotangentDescent hY hX.1 hC.1 hC.1 p.left g.left τ (𝟙 _) d R.presentation F).val
        HEq R'.morphism (k.hom ≫ biprod.desc (L.i ≫ α) v) ∧
        rationalChowReindex (X := X.X) eq (behrendFantechiVirtualClass hX hC g R' D) = V₀ ∧
        ∀ (W I : D[X.X]) (b : H.obj (Q.obj R.resolution) ⟶ W)
          (δ : W ⟶ (H.obj M)⟦(1 : ℤ)⟧) (N' : Retract I W),
          Triangle.mk o b δ ∈ distTriang _ →
          b ≫ N'.r ≫ N'.i = L.r ≫ L.i ≫ b →
          δ ≫ π⟦(1 : ℤ)⟧' = N'.r ≫ N'.i ≫ δ →
          ∃ k' : I ⊞ B ≅ W, biprod.inl ≫ k'.hom = N'.i ∧ k'.inv ≫ biprod.fst = N'.r := by
  intro z H o G L π ha fixed
  obtain ⟨F,K,T,hk,hi,j,tri,hj'⟩ := bigJFixed_arm_source C.toBase hY hX.1 hC.1 hB.1 hC.2.1
    τ hp R J U A hj hm e r hr d w
  obtain ⟨E,HE,P,rfl,hv,hπ,hφ,hfix⟩ := fixed K
  rw [← hπ,Category.assoc] at ha
  obtain ⟨Z,N,hb,hd⟩ := bigJFixed_arm_triangle_projector tri P L ha
  obtain ⟨D⟩ := exists_globalTwoTermPresentation_dmStackDerivedPullback hY hC.1 p R hX.1 τ
  have h₀ := E.isoH0
  have h₁ := E.epiHMinus1
  rw [hφ] at h₀ h₁
  obtain ⟨B,j,v,R',k,s₁,s₀,D',eq,hj,hr,hv',hf,hk',hc⟩ := bigJFixed_augmented_arm
    hX hB hC z g rfl E HE F T P L N D (perfectAmplitudeComplex_dmPullback τ hY hX.1 hm)
    _ _ _ tri ha hb hd _ _ hfix h₀ h₁ hi rfl hj'
  refine ⟨F,_,T,Z,N,B,j,v,R',k,s₁,s₀,D',eq,hk,hj,hr,hv',hf,hk',hc.trans hv,?_⟩
  intro W I b δ N' tri' hb' hd'
  rw [← hπ,Functor.map_comp] at hd'
  exact bigJFixed_cone_exchange tri tri' P L N N' ha hb hd hb' hd' j hj

end HodgeAtoms.Stack
