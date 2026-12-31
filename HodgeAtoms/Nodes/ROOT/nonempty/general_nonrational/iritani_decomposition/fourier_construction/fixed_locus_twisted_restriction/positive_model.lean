module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_model
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom
local notation "Open(" A "," X ";" j ")" => representableOpenImmersion
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X)) (StackInGroupoids.toSchPseudofunctor (StackOver.X A)) j
set_option cleanup.letToHave false

/-- Push the actual tower cycle to the ordered matching and replace
the auxiliary regular immersion by the diagonal, including the change
from expected dimension to the degree of the chosen cone. -/
theorem bigJFixed_positiveModel {X A P W T M H : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hA : IsSeparatedDMFiniteType A)
    (hP : IsSeparatedDMFiniteType P) (hW : IsSeparatedDMFiniteType W)
    (hT : IsSeparatedDMFiniteType T) (hM : IsSeparatedDMFiniteType M)
    (x : StackOver.Hom P X) (y : StackOver.Hom P A)
    (xy : IsTwoCartesian x.left y.left X.toBase A.toBase)
    (i : StackOver.Hom W T) (t : StackOver.Hom P T)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (e : StackOver.Hom (StackOver.twoFibreProduct t i) M)
    (he : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hP i t) hM e)
    (hH : IsSeparatedDMFiniteType H) (f : Hom H M) (ef : f.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hH hM f)
    (b : Hom (StackOver.twoFibreProduct t i) H)
    (hb : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hP i t) hH b)
    {Y Y₂ : StackOver S} (hY : IsSeparatedDMFiniteType Y) (hY₂ : IsSeparatedDMFiniteType Y₂)
    (j : Hom Y Y₂) (a : Hom P Y₂) (reg : IsStackRegularClosedImmersionOfCodimension d j.left)
    (link : Hom (StackOver.twoFibreProduct a j) M)
    (hlink : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY hY₂ hP j a) hM link)
    (elink : link.left.IsFiberwiseEquiv)
    (k n n' : ℤ) (u : rationalChowGroup X.X k)
    (v : rationalChowGroup A.X n) (v' : rationalChowGroup A.X n')
    (hn : n = n') (hv : HEq v v')
    (heq : bigJFixed_matchingCut hX hA hP hW hT hM x y xy i t d hi e he k n u v =
      bigJFixed_matchingCut hX hA hP hY hY₂ hM x y xy j a d reg link hlink k n u v)
    (lift : rationalChowGroup H.X (k+n-d))
    {B : StackOver S} (hB : IsSeparatedDMFiniteType B) (inc : Hom B H) (ho : Open(B,H; inc.left)) :
    let Q := StackOver.twoFibreProduct t i
    let hQ := twoFibreProduct_dmFiniteType hW hT hP i t
    let G := refinedGysin hW hT hP i t d hi (k+n)
      ((bigJFixed_chow_product hX hA hP x y xy k n).exists.choose u v)
    chowProperPushforward ℂ (k+n-d) hQ hH b hb G = lift →
    chowProperPushforward ℂ (k+n-d) hH hM f hp lift = chowProperPushforward ℂ (k+n-d) hQ hM e he G →
    let Z := StackOver.twoFibreProduct a j
    let hZ := twoFibreProduct_dmFiniteType hY hY₂ hP j a
    let V := refinedGysin hY hY₂ hP j a d reg (k+n')
      ((bigJFixed_chow_product hX hA hP x y xy k n').exists.choose u v')
    ∃ hedeg : k + n - d = k + n' - d,
      chowProperPushforward ℂ (k+n'-d) hH hM f hp
        (rationalChowReindex hedeg (chowProperPushforward ℂ (k+n-d) hQ hH b hb G)) =
      chowProperPushforward ℂ (k+n'-d) hZ hM link hlink V ∧
      ∃ w : Hom B Z, Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (w.left.vcomp link.left) (inc.left.vcomp f.left)) ∧ Open(B,Z; w.left) := by
  subst n'
  cases eq_of_heq hv
  intro Q hQ G hbG hfG Z hZ V
  obtain ⟨w, hw, hopen, _⟩ := bigJFixed_open_model hH hM hZ hB f link ef elink hp hlink inc ho
  refine ⟨rfl, ?_, w, hw, hopen⟩
  rw [rationalChowReindex_rfl, hbG, hfG]
  exact (bigJFixed_matchingCut_eq_iff hX hA hP hW hT hM x y xy i t d hi e he k n u v _).mp
    (heq.trans ((bigJFixed_matchingCut_eq_iff hX hA hP hY hY₂ hM x y xy j a d reg link hlink
      k n u v _).mpr rfl))

end HodgeAtoms
