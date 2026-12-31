module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
import HodgeAtoms.Nodes.Concepts.piecewise_bf_pullback_theory
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.base_equiv_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.fullyFaithfulOnFibres
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.fullyFaithfulOnFibres.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory

/-- Let `E'` be a pullback of the obstruction theory `E` over `X ⟶ B` to the fibre product of `X` with a
substack `i : B' ⟶ B`, and let `E''` be a pullback of `E` to an open substack `h : X'' ⟶ X'`, relative to a stack
equivalent to `B'`. Then the virtual class of `E'` restricts to the virtual class of `E''`. -/
@[blueprint "HodgeAtoms.Stack.openChowRestriction_virtualClass_of_common_pullback"]
theorem openChowRestriction_virtualClass_of_common_pullback {K : Type} [Field K]
    {X X' X'' B B' B'' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hX'' : IsSeparatedDMFiniteType X'') (hB : SmoothAlgebraicStackOfDimension B b)
    (hB' : SmoothAlgebraicStackOfDimension B' b') (hB'' : SmoothAlgebraicStackOfDimension B'' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B') (p'' : StackOver.Hom X'' B'')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B) (h : StackOver.Hom X'' X')
    (ℓ : StackOver.Hom B'' B') (hℓ : ℓ.left.IsFiberwiseEquiv) (k : StackInGroupoids.Hom B''.X B.X)
    (hk : Nonempty ((ℓ.left ≫ i.left : B''.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k))
    (hi : ∀ V, (i.left.app V).toFunctor.Full ∧ (i.left.app V).toFunctor.Faithful)
    (hh : representableOpenImmersion X'.X.toSchPseudofunctor X''.X.toSchPseudofunctor h.left)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (_ : IsObstructionBaseChangeSquare p p' g i e)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (E' : RelativePerfectObstructionTheory (X := X'.X) (Y := B'.X) p'.left hX'.1 hB'.1)
    (E'' : RelativePerfectObstructionTheory (X := X''.X) (Y := B''.X) p''.left hX''.1 hB''.1)
    (_ : E.IsBaseChangeCompatible E' g.left i.left e)
    (_ : ∃ e'' : ((h.left ≫ g.left) ≫ p.left : X''.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
        p''.left ≫ k,
      E.IsBaseChangeCompatible (X := X.X) (B := B.X) (X' := X''.X) (B' := B''.X) E''
        (h.left ≫ g.left) k e'')
    (W' : BehrendFantechiConeWitness (E := E') hX' hB' p' r₁ r₀)
    (W'' : BehrendFantechiConeWitness (E := E'') hX'' hB'' p'' s₁ s₀)
    (hd : b' + (r₀ : ℤ) - r₁ = b' + (s₀ : ℤ) - s₁) :
    rationalChowReindex (X := X''.X) hd (openChowRestriction hX'' hX' h hh _
        (behrendFantechiVirtualClass hX' hB' p' E' W')) =
      behrendFantechiVirtualClass hX'' hB'' p'' E'' W'' := by
  have hEE' : E.IsBaseChangeCompatible E' g.left i.left e := by assumption
  have hex : ∃ e'' : ((h.left ≫ g.left) ≫ p.left : X''.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
        p''.left ≫ k,
      E.IsBaseChangeCompatible (X := X.X) (B := B.X) (X' := X''.X) (B' := B''.X) E''
        (h.left ≫ g.left) k e'' := by assumption
  obtain ⟨e'', hEE''⟩ := hex
  obtain ⟨hkIso⟩ := hk
  -- `i.left` is fibrewise fully faithful, by `hi` (the proof for a closed immersion uses only this).
  have hwFF : IsFibrewiseFullyFaithful (B := SchPseudofunctor.{0})
      (a := B'.X.toSchPseudofunctor) (c := B.X.toSchPseudofunctor) i.left := by
    refine isFibrewiseFullyFaithful_of_forall (B := SchPseudofunctor.{0})
      (a := B'.X.toSchPseudofunctor) (c := B.X.toSchPseudofunctor) (w := i.left) ?_
    intro Z f g
    constructor
    · intro η₁ η₂ h1
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro T
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      have h' : η₁ ▷ i.left = η₂ ▷ i.left := h1
      have hcomp : (η₁ ▷ i.left).as.app T = (η₂ ▷ i.left).as.app T :=
        congrArg (fun m => m.as.app T) h'
      simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app] at hcomp
      have hx : ((η₁.as.app T ▷ i.left.app T)).toNatTrans.app x =
          ((η₂.as.app T ▷ i.left.app T)).toNatTrans.app x :=
        congrArg (fun m : (f.app T ≫ i.left.app T) ⟶ (g.app T ≫ i.left.app T) =>
          m.toNatTrans.app x) hcomp
      simp only [Cat.whiskerRight_app] at hx
      have hF := (hi T).2
      exact hF.map_injective hx
    · intro ξ
      let θc (T : LocallyDiscrete Scheme.{0}ᵒᵖ) : f.app T ⟶ g.app T :=
        letI hF : (i.left.app T).toFunctor.Faithful := (hi T).2
        letI hF' : (i.left.app T).toFunctor.Full := (hi T).1
        { toNatTrans :=
            { app := fun x => (i.left.app T).toFunctor.preimage ((ξ.as.app T).toNatTrans.app x)
              naturality := fun {x y} k1 => by
                apply (i.left.app T).toFunctor.map_injective
                have hnat := (ξ.as.app T).toNatTrans.naturality k1
                simpa [Functor.map_preimage] using hnat } }
      have hθc : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : Z.obj T),
          (i.left.app T).toFunctor.map ((θc T).toNatTrans.app x) =
            (ξ.as.app T).toNatTrans.app x := by
        intro T x
        have hFull : (i.left.app T).toFunctor.Full := (hi T).1
        letI := hFull
        dsimp [θc]
        exact Functor.map_preimage _ _
      let θm : Pseudofunctor.StrongTrans.Modification f g :=
        { app := θc
          naturality := fun {T T'} u => by
            apply Cat.Hom₂.ext
            apply NatTrans.ext
            funext x
            simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
            have hFaith : (i.left.app T').toFunctor.Faithful := (hi T').2
            letI := hFaith
            apply (i.left.app T').toFunctor.map_injective
            simp only [Functor.map_comp, hθc T' ((Z.map u).toFunctor.obj x)]
            have hξ := congrArg
              (fun m => m.toNatTrans.app x) (ξ.as.naturality u)
            simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hξ
            rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app g i.left u x,
              Pseudofunctor.StrongTrans.comp_naturality_hom_app f i.left u x] at hξ
            have hwx := (i.left.naturality u).hom.toNatTrans.naturality ((θc T).toNatTrans.app x)
            simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hwx
            have hθT := hθc T x
            have hwx' : (i.left.app T').toFunctor.map
                  ((B'.X.toSchPseudofunctor.map u).toFunctor.map ((θc T).toNatTrans.app x)) ≫
                (i.left.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) =
                (i.left.naturality u).hom.toNatTrans.app ((f.app T).toFunctor.obj x) ≫
                  (B.X.toSchPseudofunctor.map u).toFunctor.map
                    ((ξ.as.app T).toNatTrans.app x) := by
              rw [hθT] at hwx
              exact hwx
            have hEq : ((ξ.as.app T').toNatTrans.app ((Z.map u).toFunctor.obj x) ≫
                  (i.left.app T').toFunctor.map ((g.naturality u).hom.toNatTrans.app x)) ≫
                  (i.left.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) =
                ((i.left.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                  (i.left.app T').toFunctor.map
                    ((B'.X.toSchPseudofunctor.map u).toFunctor.map
                      ((θc T).toNatTrans.app x))) ≫
                  (i.left.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) := by
              calc
                ((ξ.as.app T').toNatTrans.app ((Z.map u).toFunctor.obj x) ≫
                    (i.left.app T').toFunctor.map ((g.naturality u).hom.toNatTrans.app x)) ≫
                    (i.left.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x)
                    = (ξ.as.app T').toNatTrans.app ((Z.map u).toFunctor.obj x) ≫
                        (i.left.app T').toFunctor.map ((g.naturality u).hom.toNatTrans.app x) ≫
                        (i.left.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) := by
                      rw [Category.assoc]
                _ = ((i.left.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                      (i.left.naturality u).hom.toNatTrans.app ((f.app T).toFunctor.obj x)) ≫
                      (B.X.toSchPseudofunctor.map u).toFunctor.map
                        ((ξ.as.app T).toNatTrans.app x) := hξ
                _ = (i.left.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                      ((i.left.naturality u).hom.toNatTrans.app ((f.app T).toFunctor.obj x) ≫
                        (B.X.toSchPseudofunctor.map u).toFunctor.map
                          ((ξ.as.app T).toNatTrans.app x)) := by
                      rw [Category.assoc]
                _ = (i.left.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                      ((i.left.app T').toFunctor.map
                          ((B'.X.toSchPseudofunctor.map u).toFunctor.map
                            ((θc T).toNatTrans.app x)) ≫
                        (i.left.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x)) := by
                      rw [← hwx']
                _ = ((i.left.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                      (i.left.app T').toFunctor.map
                        ((B'.X.toSchPseudofunctor.map u).toFunctor.map
                          ((θc T).toNatTrans.app x))) ≫
                      (i.left.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) := by
                      rw [Category.assoc]
            have hI : IsIso ((i.left.naturality u).hom.toNatTrans.app
                ((g.app T).toFunctor.obj x)) := by
              change IsIso ((Cat.Hom.toNatIso (i.left.naturality u)).hom.app
                ((g.app T).toFunctor.obj x))
              infer_instance
            haveI := hI
            exact (cancel_mono ((i.left.naturality u).hom.toNatTrans.app
              ((g.app T).toFunctor.obj x))).1 hEq }
      let θ : f ⟶ g := ⟨θm⟩
      refine ⟨θ, ?_⟩
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro T
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app]
      exact hθc T x
  -- The pasted square over `B`, then reflected along the fully faithful `i`.
  have Φ : ((h.left ≫ p'.left) ≫ i.left : X''.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      ((p''.left ≫ ℓ.left) ≫ i.left) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) h.left p'.left i.left ≪≫
      Bicategory.whiskerLeftIso h.left e.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) h.left g.left p.left).symm ≪≫
      e'' ≪≫
      @CategoryTheory.Bicategory.whiskerLeftIso SchPseudofunctor.{0} _ _ _ _ p''.left _ _
        hkIso.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) p''.left ℓ.left i.left).symm
  obtain ⟨e0, -, -⟩ := iso_of_whiskerRight_iso hwFF Φ
  -- The composite `X'' → B'' → B'` as a morphism of stacks over the field.
  have hqstr : ∀ (T : Scheme.{0}) (x : X''.X.toSchPseudofunctor.obj (.mk (op T))),
      B'.str (((p''.left.vcomp ℓ.left).app (.mk (op T))).toFunctor.obj x) = X''.str x := by
    intro T x
    exact (StackOver.Hom.str_app ℓ T ((p''.left.app (.mk (op T))).toFunctor.obj x)).trans
      (StackOver.Hom.str_app p'' T x)
  let q := StackOver.Hom.mk' (p''.left.vcomp ℓ.left) hqstr
  have hqleft : q.left = p''.left.vcomp ℓ.left := StackOver.Hom.toStrongTrans_mk' _ _
  have e_q : (h.left ≫ p'.left : X''.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) ≅
      q.left ≫ (𝟙 B'.X : StackInGroupoids.Hom B'.X B'.X) := by
    rw [hqleft]
    exact e0 ≪≫ (Bicategory.rightUnitor _).symm
  obtain ⟨G, hGcompat, hGterm⟩ := exists_pullbackTheory_of_openImmersion
    hX' hX'' hB' h hh p' q e_q E' W'
  have hflat := representableOpenImmersion_flat_pure_zero h.left hh
  obtain ⟨-, JG, -⟩ := behrendFantechi_openRestrictionConeWitness
    hX' hX'' hB' h hh hflat.1 hflat.2 p' q e_q E' G hGcompat hGterm W'.geometry
  have hopen := bigJFixed_open_class hX' hX'' hB' h hh p' q e_q E' G W' JG hGcompat rfl
  obtain ⟨c1, -⟩ := hEE'
  obtain ⟨c2, -⟩ := hGcompat
  obtain ⟨c3, -⟩ := hEE''
  let K := dmDerivedPullbackCompIso g.left h.left hX.1 hX'.1 hX''.1
  have θiso : DerivedCategory.Q.obj E''.resolution ≅ DerivedCategory.Q.obj G.resolution :=
    c3.symm ≪≫ K.app _ ≪≫ (dmStackDerivedPullback h.left hX'.1 hX''.1).mapIso c1 ≪≫ c2
  have hbase := behrendFantechiVirtualClass_eq_of_baseEquiv
    hX'' hB'' hB' p'' q ℓ hℓ ⟨eqToIso hqleft.symm⟩ E'' G W'' JG ⟨θiso⟩ rfl hd
  rw [hopen, rationalChowReindex_trans, rationalChowReindex_eq_proof _ hd, ← hbase,
    rationalChowReindex_rfl]

end HodgeAtoms.Stack
