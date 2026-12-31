module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smooth_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.def.chow.bivariant_cap.cells
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- The smooth cotangent vector bundle works for every presentation. -/
theorem bigJFixed_cotan_smooth {Y : Scheme.{0}} (f : Y ⟶ SC) [Smooth f]
    (A : RelativeDmCotangentPresentation (sm f)) :
    ∃ Ω : DifferentialStackModules (schemeStack Y),
      SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (rep Y))) Ω ∧
      Nonempty ((singleFunctor _ 0).obj Ω ≅ A.cotangentObject (dm Y) bas) := by
  obtain ⟨P,Ω,h,⟨e⟩⟩ := exists_smoothCotangent f bas
  exact ⟨Ω,h,⟨e ≪≫ (dmCotangentPresentationIso (dm Y) (dm SC) (sm f) P).symm ≪≫
    dmCotangentPresentationIso (dm Y) (dm SC) (sm f) A⟩⟩

/-- Binary cotangent comparison for a smooth product of schemes. -/
theorem bigJFixed_cotan_binary {W X Y : Scheme.{0}} (x : W ⟶ X) (y : W ⟶ Y)
    (p : X ⟶ SC) (q : Y ⟶ SC) (k : W ⟶ SC) [Smooth p] [Smooth q] [Smooth k]
    (hx : x ≫ p = k) (hy : y ≫ q = k) (xy : IsPullback x y p q)
    (e : (sm x ≫ sm p : rep W ⟶ rep SC) ≅ sm k ≫ 𝟙 (rep SC))
    (f : (sm y ≫ sm q : rep W ⟶ rep SC) ≅ sm k ≫ 𝟙 (rep SC))
    (P : RelativeDmCotangentPresentation (sm p)) (Q : RelativeDmCotangentPresentation (sm q))
    (L : RelativeDmCotangentPresentation (sm k)) :
    IsIso (biprod.desc
      (RelativeDmCotangentDescent (dm X) (dm W) bas bas (sm p) (sm k) (sm x) (𝟙 _) e P L).val
      (RelativeDmCotangentDescent (dm Y) (dm W) bas bas (sm q) (sm k) (sm y) (𝟙 _) f Q L).val) := by
  let D : StackOver SC := ⟨schemeStack SC, 𝟙 (schemeStack SC)⟩
  let U : StackOver SC := ⟨schemeStack W, sm k⟩
  let A : StackOver SC := ⟨schemeStack X, sm p⟩
  let B : StackOver SC := ⟨schemeStack Y, sm q⟩
  let a : StackOver.Hom U A := Over.homMk (sm x) ((schemeStackMap_comp_eq x p).symm.trans
    (congrArg schemeStackMap hx))
  let b : StackOver.Hom U B := Over.homMk (sm y) ((schemeStackMap_comp_eq y q).symm.trans
    (congrArg schemeStackMap hy))
  let base (V : StackOver SC) : StackOver.Hom V D := Over.homMk V.toBase (Category.comp_id _)
  obtain ⟨_,hP,⟨i⟩⟩ := bigJFixed_cotan_smooth p P
  obtain ⟨_,hQ,⟨j⟩⟩ := bigJFixed_cotan_smooth q Q
  obtain ⟨_,_,⟨l⟩⟩ := bigJFixed_cotan_smooth k L
  exact bigJFixed_product_cotangent (dm W) (dm X) (dm Y) bas bas bas a b
    (schemePullbackIsTwoCartesian xy) (𝟙 D.toOver) (𝟙 D.toOver)
    (isTwoCartesian_identities (A := D) (B := D) (𝟙 D.toOver))
    (base A) (base B) (base U) e f P Q L hP i hQ j l

end HodgeAtoms
