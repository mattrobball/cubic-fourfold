module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_model
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom
local notation "Open(" A "," X ";" j ")" => representableOpenImmersion
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X)) (StackInGroupoids.toSchPseudofunctor (StackOver.X A)) j
set_option cleanup.letToHave false
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

/-- Present the enriched diagonal cut and the ordered matching on one
slice. Pushing the Gysin class to this slice gives exactly the flat lift
of the matching class, including on the open parts of the matching. -/
theorem bigJFixed_cut_slice {X A P W T M : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hA : IsSeparatedDMFiniteType A)
    (hP : IsSeparatedDMFiniteType P) (hW : IsSeparatedDMFiniteType W)
    (hT : IsSeparatedDMFiniteType T) (hM : IsSeparatedDMFiniteType M)
    (x : StackOver.Hom P X) (y : StackOver.Hom P A)
    (xy : IsTwoCartesian x.left y.left X.toBase A.toBase)
    (i : StackOver.Hom W T) (t : StackOver.Hom P T)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (e : StackOver.Hom (StackOver.twoFibreProduct t i) M)
    (he : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hP i t) hM e)
    (ee : e.left.IsFiberwiseEquiv) :
    let Q := StackOver.twoFibreProduct t i
    let hQ := twoFibreProduct_dmFiniteType hW hT hP i t
    dmFiniteTypeProperStacks.IsProperStack Q →
    ∃ (D : FppfSliceStack S),
    let H := StackOver.ofSlice D.val D.property.1 D.property.2
    ∃ (hH : IsSeparatedDMFiniteType H) (_ : dmFiniteTypeProperStacks.IsProperStack H)
      (a : Hom H Q) (_ : a.left.IsFiberwiseEquiv)
      (b : Hom Q H) (hb : IsProperMorphismDMStacks hQ hH b),
      b.left.IsFiberwiseEquiv ∧
      (∀ {Y : Scheme.{0}} (g : StackInGroupoids.Hom Q.X (schemeStack Y)),
        b.left.vcomp (a.left.vcomp g) = g) ∧
      (∀ {Z A B : StackOver S} (j : Hom Z Q) (v : Hom Q A) (p : Hom Z A) (g : Hom A B),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (j.left.vcomp v.left) p.left) →
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((j.left.vcomp b.left).vcomp (a.left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left))) ∧
    let f : Hom H M := cmp a e
    f.left.IsFiberwiseEquiv ∧
    ∃ (hp : IsProperMorphismDMStacks hH hM f)
      (hf : IsFlatMorphismDMStacks f.left) (hd : IsPureRelativeDimensionDMStacks f.left 0)
      (ρ : Hom M H) (hρ : IsProperMorphismDMStacks hM hH ρ),
    ρ.left.IsFiberwiseEquiv ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ρ.left.vcomp f.left) (𝟙 (M.X.toSchPseudofunctor))) ∧
    ∀ (k n : ℤ) (u : rationalChowGroup X.X k) (v : rationalChowGroup A.X n),
    let l := k + n - d
    let V := bigJFixed_matchingCut hX hA hP hW hT hM x y xy i t d hi e he k n u v
    let G := refinedGysin hW hT hP i t d hi (k+n)
      ((bigJFixed_chow_product hX hA hP x y xy k n).exists.choose u v)
    let lift := rationalChowReindex (Int.add_zero l) (rationalChowFlatPullback hH hM f hf 0 hd l V)
    chowProperPushforward ℂ l hQ hH b hb G = lift ∧
    chowProperPushforward ℂ l hM hH ρ hρ V = lift ∧
    chowProperPushforward ℂ l hH hM f hp lift = chowProperPushforward ℂ l hQ hM e he G ∧
    ∀ {B : StackOver S} (hB : IsSeparatedDMFiniteType B) (j : Hom B H) (hj : Open(B,H; j.left)),
      ∃ w : Hom B Q,
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (w.left.vcomp e.left) (j.left.vcomp f.left)) ∧
        ∃ hw : Open(B,Q; w.left),
          openChowRestriction hB hH j hj l lift = openChowRestriction hB hQ w hw l G := by
  intro Q hQ pr
  obtain ⟨D,a,ea,hH,prH,ha,fa,da,inv⟩ := bigJFixed_matching_slice Q hQ pr
  obtain ⟨b,hb,eb,push,sch,cancel⟩ := bigJFixed_slice_projections hH hQ a ea ha fa da
  refine ⟨D,hH,prH,a,ea,b,hb,eb,sch,cancel,?_⟩
  intro f
  have ef : f.left.IsFiberwiseEquiv := ea.comp ee
  obtain ⟨hp,hf,hd⟩ := equiv_isProper_flat_pureDimensionZero hH hM f ef
  obtain ⟨ρ,hρ,er,cell,model⟩ := bigJFixed_cut_model hX hA hP hW hT hM x y xy i t d hi e he ee
    hH f ef hp hf hd
  refine ⟨ef,hp,hf,hd,ρ,hρ,er,cell,?_⟩
  intro k n u v l V G lift
  obtain ⟨hm,hm',ho⟩ := model k n u v
  refine ⟨?_,hm,hm',ho⟩
  apply (chowProperPushforward_bijective_of_fiberwiseEquiv hH hM f ef l).1
  have eq := chowProperPushforward_comp_eq_of_iso hH hQ hM a e f ha he hp ⟨Iso.refl _⟩ l
  rw [hm',eq,push]
  exact congrArg (chowProperPushforward ℂ l hQ hM e he) ((inv l).2 G)
end HodgeAtoms
