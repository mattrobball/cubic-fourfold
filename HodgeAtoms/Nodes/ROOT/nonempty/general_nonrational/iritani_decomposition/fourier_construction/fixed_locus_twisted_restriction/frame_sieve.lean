module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_criterion

public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- If pairs of frames lift and their section equations split, the fppf cone tests split. -/
theorem bigJFixed_frame_sieve {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n t : ℤ} {r s r₀ s₀ t₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D t)
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (hE : E.ConeHypotheses hX hA i r r₀)
    (hF : F.ConeHypotheses hY hB j s s₀)
    (hG : G.ConeHypotheses hP hD k (r+s) t₀)
    (M : StackFiniteLocallyFreeModule X.X) (N : StackFiniteLocallyFreeModule Y.X)
      (H : BigJFixedConeTest hX hA i E r r₀ M) (I : BigJFixedConeTest hY hB j F s s₀ N)
      (J : BigJFixedConeTest hP hD k G (r+s) t₀ (stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_pullback x.left M) (stackFiniteLocallyFree_pullback y.left N))) :
    let M' := stackFiniteLocallyFree_pullback x.left M
    let N' := stackFiniteLocallyFree_pullback y.left N
    (∀ (a : BigJFixedFrame H) (b : BigJFixedFrame I), ∃ c : BigJFixedFrame J,
      ∀ z : P.X.toSchPseudofunctor.CoGrothendieck,
        (Nonempty ((Pseudofunctor.CoGrothendieck.map x.left).obj z ⟶ a.c.point) →
          Nonempty ((Pseudofunctor.CoGrothendieck.map y.left).obj z ⟶ b.c.point) →
          Nonempty (z ⟶ c.c.point)) ∧
        ∀ m : (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op z),
          c.Solves z m ↔
            a.Solves ((Pseudofunctor.CoGrothendieck.map x.left).obj z)
              ((stackFiniteLocallyFree_biprod_fst M' N').val.app (op z) m) ∧
            b.Solves ((Pseudofunctor.CoGrothendieck.map y.left).obj z)
              ((stackFiniteLocallyFree_biprod_snd M' N').val.app (op z) m)) →
    ∀ (z : P.X.toSchPseudofunctor.CoGrothendieck)
      (m : (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op z)),
      J.holds z m ↔
        H.holds ((Pseudofunctor.CoGrothendieck.map x.left).obj z)
          ((stackFiniteLocallyFree_biprod_fst M' N').val.app (op z) m) ∧
        I.holds ((Pseudofunctor.CoGrothendieck.map y.left).obj z)
          ((stackFiniteLocallyFree_biprod_snd M' N').val.app (op z) m) := by
  intro M' N' pair z m
  choose C hC using pair
  let Fm : BigJFixedFrame H × BigJFixedFrame I → BigJFixedFrame J := fun ab => C ab.1 ab.2
  let Xp := Pseudofunctor.CoGrothendieck.map x.left
  let Yp := Pseudofunctor.CoGrothendieck.map y.left
  have cover : ∀ w : P.X.toSchPseudofunctor.CoGrothendieck,
      ∃ R ∈ Scheme.fppfTopology w.base, ∀ a (θ : a ⟶ w), R θ.base →
        ∃ i, Nonempty (a ⟶ (Fm i).c.point) := by
    intro w
    obtain ⟨S, hS, hs⟩ := bigJFixed_frame_cover H (Xp.obj w)
    obtain ⟨T, hT, ht⟩ := bigJFixed_frame_cover I (Yp.obj w)
    refine ⟨S ⊓ T, Scheme.fppfTopology.intersection_covering hS hT, ?_⟩
    intro a θ hθ
    obtain ⟨A, ha⟩ := hs _ (Xp.map θ) hθ.1
    obtain ⟨B, hb⟩ := ht _ (Yp.map θ) hθ.2
    exact ⟨(A,B), (hC A B a).1 ha hb⟩
  let π := stackFiniteLocallyFree_biprod_fst M' N'
  let ρ := stackFiniteLocallyFree_biprod_snd M' N'
  have split (a b) (w : P.X.toSchPseudofunctor.CoGrothendieck) (θ : w ⟶ z) :
      (Fm (a,b)).Solves w ((stackFiniteLocallyFree_biprod M' N').carrier.val.map
        ((Pseudofunctor.CoGrothendieck.map (𝟙 P.X.toSchPseudofunctor)).map θ).op m) ↔
        a.Solves (Xp.obj w) (M.carrier.val.map (Xp.map θ).op (π.val.app (op z) m)) ∧
        b.Solves (Yp.obj w) (N.carrier.val.map (Yp.map θ).op (ρ.val.app (op z) m)) := by
    have eq := congrArg (fun f : w ⟶ z =>
      (Fm (a,b)).Solves w ((stackFiniteLocallyFree_biprod M' N').carrier.val.map f.op m))
      (Pseudofunctor.CoGrothendieck.map_id_map θ)
    refine (iff_of_eq eq).trans ?_
    refine ((hC a b w).2 _).trans (and_congr ?_ ?_)
    · exact iff_of_eq (congrArg (a.Solves (Xp.obj w)) (PresheafOfModules.naturality_apply π.val θ.op m))
    · exact iff_of_eq (congrArg (b.Solves (Yp.obj w)) (PresheafOfModules.naturality_apply ρ.val θ.op m))
  have left := bigJFixed_frame_criterion H hE id (bigJFixed_frame_cover H) x.left z (π.val.app (op z) m)
  have right := bigJFixed_frame_criterion I hF id (bigJFixed_frame_cover I) y.left z (ρ.val.app (op z) m)
  have both := bigJFixed_frame_criterion J hG Fm cover (𝟙 P.X.toSchPseudofunctor) z m
  refine both.trans (Iff.trans ?_ (and_congr left right).symm)
  constructor
  · rintro ⟨R, hR, hr⟩
    refine ⟨⟨R, hR, ?_⟩, ⟨R, hR, ?_⟩⟩
    · intro w θ hθ
      obtain ⟨⟨a,b⟩, hab⟩ := hr w θ hθ
      exact ⟨a, ((split a b w θ).mp hab).1⟩
    · intro w θ hθ
      obtain ⟨⟨a,b⟩, hab⟩ := hr w θ hθ
      exact ⟨b, ((split a b w θ).mp hab).2⟩
  · rintro ⟨⟨S, hS, hs⟩, ⟨T, hT, ht⟩⟩
    refine ⟨S ⊓ T, Scheme.fppfTopology.intersection_covering hS hT, ?_⟩
    intro w θ hθ
    obtain ⟨a, ha⟩ := hs w θ hθ.1
    obtain ⟨b, hb⟩ := ht w θ hθ.2
    exact ⟨(a,b), (split a b w θ).mpr ⟨ha,hb⟩⟩

end HodgeAtoms
