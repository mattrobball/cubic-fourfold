module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# Restriction of derived descent laws along a map of action groupoids

If a descent isomorphism on the ambient action groupoid satisfies the cocycle (resp. unit)
equation, then its restriction by `fixedObstructionDescentIso` satisfies the restricted equation,
provided the face cells are compatible with the two cells of the restriction.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

section Delta

variable {X T T' T'' : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X) (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
  (hT'' : IsDeligneMumford T'')

/-- A comparison of pull-backs along `p` and `a`, read along a further map `w` as a comparison of
the pull-backs along the composites. -/
private noncomputable def deltaIso {p a : StackInGroupoids.Hom T X}
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hT).obj K ≅ (dmStackDerivedPullback a hX hT).obj K)
    (w : StackInGroupoids.Hom T' T) :
    (dmStackDerivedPullback (w.vcomp p) hX hT').obj K ≅
      (dmStackDerivedPullback (w.vcomp a) hX hT').obj K :=
  (dmDerivedPullbackCompIso p w hX hT hT').app K ≪≫
    (dmStackDerivedPullback w hT hT').mapIso δ ≪≫
    ((dmDerivedPullbackCompIso a w hX hT hT').app K).symm

private theorem deltaIso_trans {p q a : StackInGroupoids.Hom T X}
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hT).obj K ≅ (dmStackDerivedPullback q hX hT).obj K)
    (ε : (dmStackDerivedPullback q hX hT).obj K ≅ (dmStackDerivedPullback a hX hT).obj K)
    (w : StackInGroupoids.Hom T' T) :
    deltaIso hX hT hT' K (δ ≪≫ ε) w =
      deltaIso hX hT hT' K δ w ≪≫ deltaIso hX hT hT' K ε w := by
  apply Iso.ext
  simp only [deltaIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The pull-back of the comparison of a 2-cell is the comparison of the whiskered 2-cell. -/
private theorem deltaIso_two {p a : StackInGroupoids.Hom T X}
    (c : Cell(T, X; p, a)) (K : DerivedCategory (DifferentialStackModules X))
    (w : StackInGroupoids.Hom T' T) :
    deltaIso hX hT hT' K ((dmEtaleDerivedTwoMorphism hX hT c).app K) w =
      (dmEtaleDerivedTwoMorphism hX hT'
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w c)).app K := by
  have key : (dmEtaleDerivedTwoMorphism hX hT'
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w c)).app K ≪≫
        (dmDerivedPullbackCompIso a w hX hT hT').app K =
      (dmDerivedPullbackCompIso p w hX hT hT').app K ≪≫
        (dmStackDerivedPullback w hT hT').mapIso
          ((dmEtaleDerivedTwoMorphism hX hT c).app K) := by
    apply Iso.ext
    exact dmDerivedPullbackCompIso_whiskerLeft_app hX hT hT' w c K
  unfold deltaIso
  rw [← Iso.trans_assoc, ← key, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

private theorem deltaIso_factor {p a : StackInGroupoids.Hom T X}
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hT).obj K ≅ (dmStackDerivedPullback a hX hT).obj K)
    (g : StackInGroupoids.Hom T' T) (f : StackInGroupoids.Hom T'' T') :
    deltaIso hX hT hT'' K δ (f.vcomp g) =
      (dmEtaleDerivedTwoMorphism hX hT'' (Pseudofunctor.StrongTrans.associator f g p)).app K ≪≫
        deltaIso hX hT' hT'' K (deltaIso hX hT hT' K δ g) f ≪≫
        ((dmEtaleDerivedTwoMorphism hX hT''
          (Pseudofunctor.StrongTrans.associator f g a)).app K).symm := by
  have key : ∀ q : StackInGroupoids.Hom T X,
      (dmEtaleDerivedTwoMorphism hX hT'' (Pseudofunctor.StrongTrans.associator f g q)).app K ≪≫
          (dmDerivedPullbackCompIso (g.vcomp q) f hX hT' hT'').app K ≪≫
          (dmStackDerivedPullback f hT' hT'').mapIso
            ((dmDerivedPullbackCompIso q g hX hT hT').app K) =
        (dmDerivedPullbackCompIso q (f.vcomp g) hX hT hT'').app K ≪≫
          (dmDerivedPullbackCompIso g f hT hT' hT'').app
            ((dmStackDerivedPullback q hX hT).obj K) := by
    intro q
    apply Iso.ext
    exact dmDerivedPullbackCompIso_assoc_app hX hT hT' hT'' q g f K
  have hn : (dmStackDerivedPullback (f.vcomp g) hT hT'').mapIso δ ≪≫
        (dmDerivedPullbackCompIso g f hT hT' hT'').app ((dmStackDerivedPullback a hX hT).obj K) =
      (dmDerivedPullbackCompIso g f hT hT' hT'').app ((dmStackDerivedPullback p hX hT).obj K) ≪≫
        (dmStackDerivedPullback f hT' hT'').mapIso
          ((dmStackDerivedPullback g hT hT').mapIso δ) := by
    apply Iso.ext
    exact (dmDerivedPullbackCompIso g f hT hT' hT'').hom.naturality δ.hom
  have ha : ((dmDerivedPullbackCompIso a (f.vcomp g) hX hT hT'').app K).symm =
      (dmDerivedPullbackCompIso g f hT hT' hT'').app ((dmStackDerivedPullback a hX hT).obj K) ≪≫
        ((dmStackDerivedPullback f hT' hT'').mapIso
          ((dmDerivedPullbackCompIso a g hX hT hT').app K)).symm ≪≫
        ((dmDerivedPullbackCompIso (g.vcomp a) f hX hT' hT'').app K).symm ≪≫
        ((dmEtaleDerivedTwoMorphism hX hT''
          (Pseudofunctor.StrongTrans.associator f g a)).app K).symm := by
    have h : (dmDerivedPullbackCompIso a (f.vcomp g) hX hT hT'').app K =
        ((dmEtaleDerivedTwoMorphism hX hT'' (Pseudofunctor.StrongTrans.associator f g a)).app K ≪≫
          (dmDerivedPullbackCompIso (g.vcomp a) f hX hT' hT'').app K ≪≫
          (dmStackDerivedPullback f hT' hT'').mapIso
            ((dmDerivedPullbackCompIso a g hX hT hT').app K)) ≪≫
          ((dmDerivedPullbackCompIso g f hT hT' hT'').app
            ((dmStackDerivedPullback a hX hT).obj K)).symm := by
      rw [key a, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    rw [h]
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  unfold deltaIso
  rw [ha, ← Iso.trans_assoc ((dmStackDerivedPullback (f.vcomp g) hT hT'').mapIso δ), hn,
    Iso.trans_assoc, ← Iso.trans_assoc ((dmDerivedPullbackCompIso p (f.vcomp g) hX hT hT'').app K),
    ← key p]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_assoc]

private theorem deltaIso_face {p a : StackInGroupoids.Hom T X}
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hT).obj K ≅ (dmStackDerivedPullback a hX hT).obj K)
    {w y : StackInGroupoids.Hom T' T} (c : Cell(T', T; w, y)) :
    deltaIso hX hT hT' K δ w =
      (dmEtaleDerivedTwoMorphism hX hT'
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c p)).app K ≪≫
        deltaIso hX hT hT' K δ y ≪≫
        ((dmEtaleDerivedTwoMorphism hX hT'
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c a)).app K).symm := by
  have key : ∀ q : StackInGroupoids.Hom T X,
      (dmEtaleDerivedTwoMorphism hX hT'
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c q)).app K ≪≫
          (dmDerivedPullbackCompIso q y hX hT hT').app K =
        (dmDerivedPullbackCompIso q w hX hT hT').app K ≪≫
          (dmEtaleDerivedTwoMorphism hT hT' c).app ((dmStackDerivedPullback q hX hT).obj K) := by
    intro q
    apply Iso.ext
    exact dmDerivedPullbackCompIso_whiskerRight_app hX hT hT' q c K
  have hn : (dmStackDerivedPullback w hT hT').mapIso δ ≪≫
        (dmEtaleDerivedTwoMorphism hT hT' c).app ((dmStackDerivedPullback a hX hT).obj K) =
      (dmEtaleDerivedTwoMorphism hT hT' c).app ((dmStackDerivedPullback p hX hT).obj K) ≪≫
        (dmStackDerivedPullback y hT hT').mapIso δ := by
    apply Iso.ext
    exact (dmEtaleDerivedTwoMorphism hT hT' c).hom.naturality δ.hom
  have ha : ((dmDerivedPullbackCompIso a w hX hT hT').app K).symm =
      (dmEtaleDerivedTwoMorphism hT hT' c).app ((dmStackDerivedPullback a hX hT).obj K) ≪≫
        ((dmDerivedPullbackCompIso a y hX hT hT').app K).symm ≪≫
        ((dmEtaleDerivedTwoMorphism hX hT'
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c a)).app K).symm := by
    have h : (dmDerivedPullbackCompIso a w hX hT hT').app K =
        ((dmEtaleDerivedTwoMorphism hX hT'
              (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c a)).app K ≪≫
            (dmDerivedPullbackCompIso a y hX hT hT').app K) ≪≫
          ((dmEtaleDerivedTwoMorphism hT hT' c).app
            ((dmStackDerivedPullback a hX hT).obj K)).symm := by
      rw [key a, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    rw [h]
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  unfold deltaIso
  rw [ha, ← Iso.trans_assoc ((dmStackDerivedPullback w hT hT').mapIso δ), hn,
    Iso.trans_assoc, ← Iso.trans_assoc ((dmDerivedPullbackCompIso p w hX hT hT').app K),
    ← key p]
  simp only [Iso.trans_assoc]

/-- The cocycle equation, read on the pull-backs along the composites. -/
private theorem deltaIso_cocycle_iff {p a : StackInGroupoids.Hom T X}
    {d₀ d₁ d₂ : StackInGroupoids.Hom T' T}
    (H₀₁ : d₁.vcomp p = d₀.vcomp p) (H₀₂ : d₀.vcomp a = d₂.vcomp p)
    (H₂₁ : d₂.vcomp a = d₁.vcomp a)
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hT).obj K ≅ (dmStackDerivedPullback a hX hT).obj K) :
    (dmStackDerivedPullback d₁ hT hT').mapIso δ =
        dmDerivedCocycleIso hX hT hT' inferInstance inferInstance inferInstance H₀₁ H₀₂ H₂₁ K δ ↔
      deltaIso hX hT hT' K δ d₁ =
        (dmEtaleDerivedTwoMorphism hX hT' (eqToIso H₀₁)).app K ≪≫
        deltaIso hX hT hT' K δ d₀ ≪≫
        (dmEtaleDerivedTwoMorphism hX hT' (eqToIso H₀₂)).app K ≪≫
        deltaIso hX hT hT' K δ d₂ ≪≫
        (dmEtaleDerivedTwoMorphism hX hT' (eqToIso H₂₁)).app K := by
  have hsq : ∀ {d d' : StackInGroupoids.Hom T' T} {g g' : StackInGroupoids.Hom T X}
      (e : d.vcomp g = d'.vcomp g'),
      dmDerivedPullbackSquareIso hX hT hT hT' e K =
        ((dmDerivedPullbackCompIso g d hX hT hT').app K).symm ≪≫
          (dmEtaleDerivedTwoMorphism hX hT' (eqToIso e)).app K ≪≫
          (dmDerivedPullbackCompIso g' d' hX hT hT').app K := by
    intro d d' g g' e
    have heq : dmStackDerivedPullbackEqualityAppIso _ _ e hX hT' K =
        (dmEtaleDerivedTwoMorphism hX hT' (eqToIso e)).app K := by
      have aux : ∀ {f f' : StackInGroupoids.Hom T' X} (h : f = f'),
          dmStackDerivedPullbackEqualityAppIso f f' h hX hT' K =
            (dmEtaleDerivedTwoMorphism hX hT' (eqToIso h)).app K := by
        intro f f' h
        subst h
        rw [dmStackDerivedPullbackEqualityAppIso_rfl]
        apply Iso.ext
        exact (dmEtaleDerivedTwoMorphism_refl_app hX hT' f K).symm
      exact aux e
    have h := dmDerivedPullbackSquareIso_hom hX hT hT hT' e K
    rw [heq] at h
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom]
    exact ((Iso.eq_inv_comp ((dmDerivedPullbackCompIso g d hX hT hT').app K)).mpr h)
  have hR : (dmEtaleDerivedTwoMorphism hX hT' (eqToIso H₀₁)).app K ≪≫
        deltaIso hX hT hT' K δ d₀ ≪≫
        (dmEtaleDerivedTwoMorphism hX hT' (eqToIso H₀₂)).app K ≪≫
        deltaIso hX hT hT' K δ d₂ ≪≫
        (dmEtaleDerivedTwoMorphism hX hT' (eqToIso H₂₁)).app K =
      (dmDerivedPullbackCompIso p d₁ hX hT hT').app K ≪≫
        dmDerivedCocycleIso hX hT hT' inferInstance inferInstance inferInstance H₀₁ H₀₂ H₂₁ K δ ≪≫
        ((dmDerivedPullbackCompIso a d₁ hX hT hT').app K).symm := by
    rw [dmDerivedCocycleIso_eq, hsq, hsq, hsq]
    simp only [deltaIso, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id,
      Iso.trans_refl]
  rw [hR]
  unfold deltaIso
  constructor
  · intro h
    rw [h]
  · intro h
    have h' := congrArg (fun z => ((dmDerivedPullbackCompIso p d₁ hX hT hT').app K).symm ≪≫ z ≪≫
      (dmDerivedPullbackCompIso a d₁ hX hT hT').app K) h
    simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl] using h'

/-- The unit equation, read on the pull-back along the composite. -/
private theorem deltaIso_unit_iff {p a : StackInGroupoids.Hom T X}
    {d : StackInGroupoids.Hom X T}
    (Hp : d.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ha : d.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hT).obj K ≅ (dmStackDerivedPullback a hX hT).obj K) :
    (dmStackDerivedPullback d hT hX).mapIso δ =
        dmDerivedUnitIso hX hT inferInstance inferInstance Hp Ha K ↔
      deltaIso hX hT hX K δ d =
        (dmEtaleDerivedTwoMorphism hX hX (eqToIso (Hp.trans Ha.symm))).app K := by
  have hsec : ∀ {g : StackInGroupoids.Hom T X}
      (e : d.vcomp g = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor),
      dmDerivedPullbackSectionIso hX hT e K =
        ((dmDerivedPullbackCompIso g d hX hT hX).app K).symm ≪≫
          (dmEtaleDerivedTwoMorphism hX hX (eqToIso e)).app K ≪≫
          (dmDerivedPullbackIdentityIso X hX).app K := by
    intro g e
    have aux : ∀ {f f' : StackInGroupoids.Hom X X} (h : f = f'),
        dmStackDerivedPullbackEqualityAppIso f f' h hX hX K =
          (dmEtaleDerivedTwoMorphism hX hX (eqToIso h)).app K := by
      intro f f' h
      subst h
      rw [dmStackDerivedPullbackEqualityAppIso_rfl]
      apply Iso.ext
      exact (dmEtaleDerivedTwoMorphism_refl_app hX hX f K).symm
    have h := dmDerivedPullbackSectionIso_hom hX hT e K
    rw [aux] at h
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom]
    exact ((Iso.eq_inv_comp ((dmDerivedPullbackCompIso g d hX hT hX).app K)).mpr h)
  have htw : (dmEtaleDerivedTwoMorphism hX hX (eqToIso (Hp.trans Ha.symm))).app K =
      (dmEtaleDerivedTwoMorphism hX hX (eqToIso Hp)).app K ≪≫
        ((dmEtaleDerivedTwoMorphism hX hX (eqToIso Ha)).app K).symm := by
    have h : @Iso.trans _ Pseudofunctor.StrongTrans.homCategory _ _ _
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (Hp.trans Ha.symm))
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ Ha) =
        @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ Hp := by
      apply Iso.ext
      simp
    have h' : (dmEtaleDerivedTwoMorphism hX hX (eqToIso (Hp.trans Ha.symm))).app K ≪≫
        (dmEtaleDerivedTwoMorphism hX hX (eqToIso Ha)).app K =
        (dmEtaleDerivedTwoMorphism hX hX (eqToIso Hp)).app K := by
      rw [← h]
      apply Iso.ext
      exact (dmEtaleDerivedTwoMorphism_trans_app hX hX _ _ K).symm
    rw [← h', Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hR : (dmEtaleDerivedTwoMorphism hX hX (eqToIso (Hp.trans Ha.symm))).app K =
      (dmDerivedPullbackCompIso p d hX hT hX).app K ≪≫
        dmDerivedUnitIso hX hT inferInstance inferInstance Hp Ha K ≪≫
        ((dmDerivedPullbackCompIso a d hX hT hX).app K).symm := by
    rw [htw, dmDerivedUnitIso_eq, hsec, hsec]
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.self_symm_id_assoc,
      Iso.self_symm_id, Iso.trans_refl]
  rw [hR]
  unfold deltaIso
  constructor
  · intro h
    rw [h]
  · intro h
    have h' := congrArg (fun z => ((dmDerivedPullbackCompIso p d hX hT hX).app K).symm ≪≫ z ≪≫
      (dmDerivedPullbackCompIso a d hX hT hX).app K) h
    simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl] using h'

/-- The comparison of an equality of maps `u = v` at a pulled back object `i^* K` is the comparison of
the equality `u ≫ i = v ≫ i`, read through the composition comparisons. -/
private theorem deltaIso_eqComp {F : StackInGroupoids.{u}} (hF : IsDeligneMumford F)
    (hT' : IsDeligneMumford T') (i : StackInGroupoids.Hom F X)
    (K : DerivedCategory (DifferentialStackModules X))
    {u v : StackInGroupoids.Hom T' F} (E : u = v) :
    (dmDerivedPullbackCompIso i u hX hF hT').app K ≪≫
        (dmEtaleDerivedTwoMorphism hF hT' (f := u) (g := v)
            (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ E)).app
          ((dmStackDerivedPullback i hX hF).obj K) =
      (dmEtaleDerivedTwoMorphism hX hT' (f := u.vcomp i) (g := v.vcomp i)
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
            (congrArg (fun k => k.vcomp i) E))).app K ≪≫
        (dmDerivedPullbackCompIso i v hX hF hT').app K := by
  have w : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ E) i =
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (congrArg (fun k => k.vcomp i) E) := by
    subst E
    apply Iso.ext
    exact Bicategory.id_whiskerRight (B := SchPseudofunctor.{u}) u i
  rw [← w]
  apply Iso.ext
  exact (dmDerivedPullbackCompIso_whiskerRight_app hX hF hT' i
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ E) K).symm

end Delta

section Restrict

variable {F X TF TX TTF : StackInGroupoids.{u}}
  (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
  (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
  (before : Cell(TF, X; p'.vcomp i, h.vcomp p))
  (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
  (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hTX : IsDeligneMumford TX)
  (hTF : IsDeligneMumford TF) (hTTF : IsDeligneMumford TTF)

/-- The restricted comparison, read along a map `e`, is the ambient comparison read along `d`
and pulled back along `hh`, conjugated by the pasted cells. -/
private theorem deltaIso_restrict {TT : StackInGroupoids.{u}} (hTT : IsDeligneMumford TT)
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (e : StackInGroupoids.Hom TTF TF) (d : StackInGroupoids.Hom TT TX)
    (hh : StackInGroupoids.Hom TTF TT) (c : Cell(TTF, TX; e.vcomp h, hh.vcomp d)) :
    deltaIso hF hTF hTTF ((dmStackDerivedPullback i hX hF).obj K)
      (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ) e =
      ((dmDerivedPullbackCompIso i (e.vcomp p') hX hF hTTF).app K).symm ≪≫
        (dmEtaleDerivedTwoMorphism hX hTTF (pasteSquareCells before c)).app K ≪≫
        deltaIso hX hTT hTTF K (deltaIso hX hTX hTT K δ d) hh ≪≫
        ((dmEtaleDerivedTwoMorphism hX hTTF (pasteSquareCells after c)).app K).symm ≪≫
        (dmDerivedPullbackCompIso i (e.vcomp a') hX hF hTTF).app K := by
  have tt : ∀ {u v w : StackInGroupoids.Hom TTF X} (x : Cell(TTF, X; u, v))
      (y : Cell(TTF, X; v, w)),
      (dmEtaleDerivedTwoMorphism hX hTTF (x ≪≫ y)).app K =
        (dmEtaleDerivedTwoMorphism hX hTTF x).app K ≪≫
          (dmEtaleDerivedTwoMorphism hX hTTF y).app K := by
    intro u v w x y
    apply Iso.ext
    exact dmEtaleDerivedTwoMorphism_trans_app hX hTTF x y K
  have ts : ∀ {u v : StackInGroupoids.Hom TTF X} (x : Cell(TTF, X; u, v)),
      (dmEtaleDerivedTwoMorphism hX hTTF x.symm).app K =
        ((dmEtaleDerivedTwoMorphism hX hTTF x).app K).symm := by
    intro u v x
    have h1 := tt x.symm x
    rw [Iso.symm_self_id] at h1
    have h2 : (dmEtaleDerivedTwoMorphism hX hTTF (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory v)).app K = Iso.refl _ := by
      apply Iso.ext
      exact dmEtaleDerivedTwoMorphism_refl_app hX hTTF v K
    rw [h2] at h1
    have h3 := congrArg (fun z => z ≪≫ ((dmEtaleDerivedTwoMorphism hX hTTF x).app K).symm) h1
    simpa only [Iso.refl_trans, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h3.symm
  have hδF : fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ =
      ((dmDerivedPullbackCompIso i p' hX hF hTF).app K).symm ≪≫
        (dmEtaleDerivedTwoMorphism hX hTF before).app K ≪≫
        deltaIso hX hTX hTF K δ h ≪≫
        ((dmEtaleDerivedTwoMorphism hX hTF after).app K).symm ≪≫
        (dmDerivedPullbackCompIso i a' hX hF hTF).app K := by
    rw [fixedObstructionDescentIso_def]
    unfold dmDerivedPullbackSquareOfTwoCell deltaIso
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Iso.trans_inv,
      Iso.symm_inv, NatTrans.comp_app, Category.assoc]
  have hassoc : ∀ q' : StackInGroupoids.Hom TF F,
      (dmEtaleDerivedTwoMorphism hX hTTF (Pseudofunctor.StrongTrans.associator e q' i)).app K ≪≫
          (dmDerivedPullbackCompIso (q'.vcomp i) e hX hTF hTTF).app K ≪≫
          (dmStackDerivedPullback e hTF hTTF).mapIso
            ((dmDerivedPullbackCompIso i q' hX hF hTF).app K) =
        (dmDerivedPullbackCompIso i (e.vcomp q') hX hF hTTF).app K ≪≫
          (dmDerivedPullbackCompIso q' e hF hTF hTTF).app
            ((dmStackDerivedPullback i hX hF).obj K) := by
    intro q'
    apply Iso.ext
    exact dmDerivedPullbackCompIso_assoc_app hX hF hTF hTTF i q' e K
  have hp : (dmDerivedPullbackCompIso p' e hF hTF hTTF).app
        ((dmStackDerivedPullback i hX hF).obj K) ≪≫
        ((dmStackDerivedPullback e hTF hTTF).mapIso
          ((dmDerivedPullbackCompIso i p' hX hF hTF).app K)).symm =
      ((dmDerivedPullbackCompIso i (e.vcomp p') hX hF hTTF).app K).symm ≪≫
        (dmEtaleDerivedTwoMorphism hX hTTF
          (Pseudofunctor.StrongTrans.associator e p' i)).app K ≪≫
        (dmDerivedPullbackCompIso (p'.vcomp i) e hX hTF hTTF).app K := by
    have h := congrArg (fun z =>
      ((dmDerivedPullbackCompIso i (e.vcomp p') hX hF hTTF).app K).symm ≪≫ z ≪≫
        ((dmStackDerivedPullback e hTF hTTF).mapIso
          ((dmDerivedPullbackCompIso i p' hX hF hTF).app K)).symm) (hassoc p')
    simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id, Iso.trans_refl]
      using h.symm
  have ha : (dmStackDerivedPullback e hTF hTTF).mapIso
          ((dmDerivedPullbackCompIso i a' hX hF hTF).app K) ≪≫
        ((dmDerivedPullbackCompIso a' e hF hTF hTTF).app
          ((dmStackDerivedPullback i hX hF).obj K)).symm =
      ((dmDerivedPullbackCompIso (a'.vcomp i) e hX hTF hTTF).app K).symm ≪≫
        ((dmEtaleDerivedTwoMorphism hX hTTF
          (Pseudofunctor.StrongTrans.associator e a' i)).app K).symm ≪≫
        (dmDerivedPullbackCompIso i (e.vcomp a') hX hF hTTF).app K := by
    have h := congrArg (fun z =>
      (((dmEtaleDerivedTwoMorphism hX hTTF
          (Pseudofunctor.StrongTrans.associator e a' i)).app K ≪≫
        (dmDerivedPullbackCompIso (a'.vcomp i) e hX hTF hTTF).app K)).symm ≪≫ z ≪≫
        ((dmDerivedPullbackCompIso a' e hF hTF hTTF).app
          ((dmStackDerivedPullback i hX hF).obj K)).symm) (hassoc a')
    simpa only [Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id,
      Iso.trans_refl] using h
  have hbefore : (dmDerivedPullbackCompIso (p'.vcomp i) e hX hTF hTTF).app K ≪≫
        (dmStackDerivedPullback e hTF hTTF).mapIso
          ((dmEtaleDerivedTwoMorphism hX hTF before).app K) =
      (dmEtaleDerivedTwoMorphism hX hTTF
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e before)).app K ≪≫
        (dmDerivedPullbackCompIso (h.vcomp p) e hX hTF hTTF).app K := by
    apply Iso.ext
    exact (dmDerivedPullbackCompIso_whiskerLeft_app hX hTF hTTF e before K).symm
  have hafter : ((dmStackDerivedPullback e hTF hTTF).mapIso
          ((dmEtaleDerivedTwoMorphism hX hTF after).app K)).symm ≪≫
        ((dmDerivedPullbackCompIso (a'.vcomp i) e hX hTF hTTF).app K).symm =
      ((dmDerivedPullbackCompIso (h.vcomp a) e hX hTF hTTF).app K).symm ≪≫
        ((dmEtaleDerivedTwoMorphism hX hTTF
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e after)).app K).symm := by
    have h1 : (dmDerivedPullbackCompIso (a'.vcomp i) e hX hTF hTTF).app K ≪≫
          (dmStackDerivedPullback e hTF hTTF).mapIso
            ((dmEtaleDerivedTwoMorphism hX hTF after).app K) =
        (dmEtaleDerivedTwoMorphism hX hTTF
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e after)).app K ≪≫
          (dmDerivedPullbackCompIso (h.vcomp a) e hX hTF hTTF).app K := by
      apply Iso.ext
      exact (dmDerivedPullbackCompIso_whiskerLeft_app hX hTF hTTF e after K).symm
    have h2 := congrArg Iso.symm h1
    simpa only [Iso.trans_symm] using h2
  have hpull : deltaIso hF hTF hTTF ((dmStackDerivedPullback i hX hF).obj K)
        (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ) e =
      ((dmDerivedPullbackCompIso i (e.vcomp p') hX hF hTTF).app K).symm ≪≫
        (dmEtaleDerivedTwoMorphism hX hTTF
          (Pseudofunctor.StrongTrans.associator e p' i)).app K ≪≫
        (dmEtaleDerivedTwoMorphism hX hTTF
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e before)).app K ≪≫
        deltaIso hX hTF hTTF K (deltaIso hX hTX hTF K δ h) e ≪≫
        ((dmEtaleDerivedTwoMorphism hX hTTF
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e after)).app K).symm ≪≫
        ((dmEtaleDerivedTwoMorphism hX hTTF
          (Pseudofunctor.StrongTrans.associator e a' i)).app K).symm ≪≫
        (dmDerivedPullbackCompIso i (e.vcomp a') hX hF hTTF).app K := by
    rw [hδF]
    unfold deltaIso
    simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_assoc]
    rw [← Iso.trans_assoc ((dmDerivedPullbackCompIso p' e hF hTF hTTF).app _), hp]
    simp only [Iso.trans_assoc]
    rw [← Iso.trans_assoc ((dmDerivedPullbackCompIso (p'.vcomp i) e hX hTF hTTF).app K), hbefore, ha]
    simp only [Iso.trans_assoc]
    rw [← Iso.trans_assoc (((dmStackDerivedPullback e hTF hTTF).mapIso
      ((dmEtaleDerivedTwoMorphism hX hTF after).app K)).symm), hafter]
    simp only [Iso.trans_assoc]
  have hfac := deltaIso_factor hX hTX hTF hTTF K δ h e
  have hfac' : deltaIso hX hTF hTTF K (deltaIso hX hTX hTF K δ h) e =
      ((dmEtaleDerivedTwoMorphism hX hTTF
          (Pseudofunctor.StrongTrans.associator e h p)).app K).symm ≪≫
        deltaIso hX hTX hTTF K δ (e.vcomp h) ≪≫
        (dmEtaleDerivedTwoMorphism hX hTTF
          (Pseudofunctor.StrongTrans.associator e h a)).app K := by
    rw [hfac]
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  rw [hpull, hfac', deltaIso_face hX hTX hTTF K δ c, deltaIso_factor hX hTX hTT hTTF K δ d hh]
  simp only [pasteSquareCells, tt, ts, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

end Restrict

section Laws

variable {F X TF TX : StackInGroupoids.{u}}
  (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
  (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
  (before : Cell(TF, X; p'.vcomp i, h.vcomp p))
  (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
  (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hTX : IsDeligneMumford TX)
  (hTF : IsDeligneMumford TF)

/-- The restriction of a descent isomorphism satisfying the cocycle equation satisfies the cocycle
equation, when the face cells are compatible with the two cells of the restriction. -/
theorem fixedObstructionDescentIso_cocycle
    {TTF TTX : StackInGroupoids.{u}} (hTTF : IsDeligneMumford TTF) (hTTX : IsDeligneMumford TTX)
    (hh : StackInGroupoids.Hom TTF TTX)
    {d₀ d₁ d₂ : StackInGroupoids.Hom TTX TX} {e₀ e₁ e₂ : StackInGroupoids.Hom TTF TF}
    (c₀ : Cell(TTF, TX; e₀.vcomp h, hh.vcomp d₀))
    (c₁ : Cell(TTF, TX; e₁.vcomp h, hh.vcomp d₁))
    (c₂ : Cell(TTF, TX; e₂.vcomp h, hh.vcomp d₂))
    (H₀₁ : d₁.vcomp p = d₀.vcomp p) (H₀₂ : d₀.vcomp a = d₂.vcomp p)
    (H₂₁ : d₂.vcomp a = d₁.vcomp a)
    (E₀₁ : e₁.vcomp p' = e₀.vcomp p') (E₀₂ : e₀.vcomp a' = e₂.vcomp p')
    (E₂₁ : e₂.vcomp a' = e₁.vcomp a')
    (h₁ : pasteSquareCells before c₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ H₀₁) =
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          (congrArg (fun k => k.vcomp i) E₀₁) ≪≫ pasteSquareCells before c₀)
    (h₂ : pasteSquareCells after c₀ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ H₀₂) =
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          (congrArg (fun k => k.vcomp i) E₀₂) ≪≫ pasteSquareCells before c₂)
    (h₃ : pasteSquareCells after c₂ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ H₂₁) =
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          (congrArg (fun k => k.vcomp i) E₂₁) ≪≫ pasteSquareCells after c₁)
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (hδ : (dmStackDerivedPullback d₁ hTX hTTX).mapIso δ =
      dmDerivedCocycleIso hX hTX hTTX inferInstance inferInstance inferInstance H₀₁ H₀₂ H₂₁ K δ) :
    (dmStackDerivedPullback e₁ hTF hTTF).mapIso
        (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ) =
      dmDerivedCocycleIso hF hTF hTTF inferInstance inferInstance inferInstance E₀₁ E₀₂ E₂₁
        ((dmStackDerivedPullback i hX hF).obj K)
        (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ) := by
  have tt : ∀ {u v w : StackInGroupoids.Hom TTF X} (x : Cell(TTF, X; u, v))
      (y : Cell(TTF, X; v, w)),
      (dmEtaleDerivedTwoMorphism hX hTTF (x ≪≫ y)).app K =
        (dmEtaleDerivedTwoMorphism hX hTTF x).app K ≪≫
          (dmEtaleDerivedTwoMorphism hX hTTF y).app K := by
    intro u v w x y
    apply Iso.ext
    exact dmEtaleDerivedTwoMorphism_trans_app hX hTTF x y K
  have ts : ∀ {u v : StackInGroupoids.Hom TTF X} (x : Cell(TTF, X; u, v)),
      (dmEtaleDerivedTwoMorphism hX hTTF x.symm).app K =
        ((dmEtaleDerivedTwoMorphism hX hTTF x).app K).symm := by
    intro u v x
    have h1 := tt x.symm x
    rw [Iso.symm_self_id] at h1
    have h2 : (dmEtaleDerivedTwoMorphism hX hTTF (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory v)).app K = Iso.refl _ := by
      apply Iso.ext
      exact dmEtaleDerivedTwoMorphism_refl_app hX hTTF v K
    rw [h2] at h1
    have h3 := congrArg (fun z => z ≪≫ ((dmEtaleDerivedTwoMorphism hX hTTF x).app K).symm) h1
    simpa only [Iso.refl_trans, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h3.symm
  rw [deltaIso_cocycle_iff hX hTX hTTX H₀₁ H₀₂ H₂₁] at hδ
  rw [deltaIso_cocycle_iff hF hTF hTTF E₀₁ E₀₂ E₂₁]
  have hQ := congrArg (fun z => deltaIso hX hTTX hTTF K z hh) hδ
  simp only [deltaIso_trans, deltaIso_two] at hQ
  rw [deltaIso_restrict i h p a p' a' before after hX hF hTX hTF hTTF hTTX K δ e₀ d₀ hh c₀,
    deltaIso_restrict i h p a p' a' before after hX hF hTX hTF hTTF hTTX K δ e₁ d₁ hh c₁,
    deltaIso_restrict i h p a p' a' before after hX hF hTX hTF hTTF hTTX K δ e₂ d₂ hh c₂]
  generalize pasteSquareCells before c₀ = P₀ at h₁ ⊢
  generalize pasteSquareCells before c₁ = P₁ at h₁ ⊢
  generalize pasteSquareCells before c₂ = P₂ at h₂ ⊢
  generalize pasteSquareCells after c₀ = R₀ at h₂ ⊢
  generalize pasteSquareCells after c₁ = R₁ at h₃ ⊢
  generalize pasteSquareCells after c₂ = R₂ at h₃ ⊢
  have k₁ := congrArg (fun z => (dmEtaleDerivedTwoMorphism hX hTTF z).app K) h₁
  have k₂ := congrArg (fun z =>
    ((dmEtaleDerivedTwoMorphism hX hTTF R₀).app K).symm ≪≫ z)
    (congrArg (fun z => (dmEtaleDerivedTwoMorphism hX hTTF z).app K) h₂)
  have k₃ := congrArg (fun z =>
    ((dmEtaleDerivedTwoMorphism hX hTTF R₂).app K).symm ≪≫ z ≪≫
      ((dmEtaleDerivedTwoMorphism hX hTTF R₁).app K).symm)
    (congrArg (fun z => (dmEtaleDerivedTwoMorphism hX hTTF z).app K) h₃)
  simp only [tt] at k₁ k₂ k₃
  simp only [Iso.symm_self_id_assoc] at k₂
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id, Iso.trans_refl] at k₃
  have t₀₁ := congrArg (fun z => ((dmDerivedPullbackCompIso i (e₁.vcomp p') hX hF hTTF).app K).symm ≪≫ z)
    (deltaIso_eqComp hX hF hTTF i K E₀₁)
  simp only [Iso.symm_self_id_assoc] at t₀₁
  have t₀₂ := congrArg (fun z => ((dmDerivedPullbackCompIso i (e₀.vcomp a') hX hF hTTF).app K).symm ≪≫ z)
    (deltaIso_eqComp hX hF hTTF i K E₀₂)
  simp only [Iso.symm_self_id_assoc] at t₀₂
  have t₂₁ := congrArg (fun z => ((dmDerivedPullbackCompIso i (e₂.vcomp a') hX hF hTTF).app K).symm ≪≫ z)
    (deltaIso_eqComp hX hF hTTF i K E₂₁)
  simp only [Iso.symm_self_id_assoc] at t₂₁
  rw [t₀₁, t₀₂, t₂₁, hQ, k₂]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
  rw [← Iso.trans_assoc ((dmEtaleDerivedTwoMorphism hX hTTF P₁).app K),
    k₁, ← Iso.trans_assoc ((dmEtaleDerivedTwoMorphism hX hTTF
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ H₂₁))).app K), k₃]
  simp only [Iso.trans_assoc]

/-- The restriction of a descent isomorphism satisfying the unit equation satisfies the unit
equation, when the unit cell is compatible with the two cells of the restriction. -/
theorem fixedObstructionDescentIso_unit
    {uF : StackInGroupoids.Hom F TF} {uX : StackInGroupoids.Hom X TX}
    (cu : Cell(F, TX; uF.vcomp h, i.vcomp uX))
    (Hp : uX.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ha : uX.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ep : uF.vcomp p' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (Ea : uF.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (hunit : pasteSquareCells before cu ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqToIso Hp) =
      eqToIso (congrArg (fun k => k.vcomp i) (Ep.trans Ea.symm)) ≪≫ pasteSquareCells after cu ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqToIso Ha))
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (hδ : (dmStackDerivedPullback uX hTX hX).mapIso δ =
      dmDerivedUnitIso hX hTX inferInstance inferInstance Hp Ha K) :
    (dmStackDerivedPullback uF hTF hF).mapIso
        (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ) =
      dmDerivedUnitIso hF hTF inferInstance inferInstance Ep Ea
        ((dmStackDerivedPullback i hX hF).obj K) := by
  have tt : ∀ {u v w : StackInGroupoids.Hom F X} (x : Cell(F, X; u, v))
      (y : Cell(F, X; v, w)),
      (dmEtaleDerivedTwoMorphism hX hF (x ≪≫ y)).app K =
        (dmEtaleDerivedTwoMorphism hX hF x).app K ≪≫
          (dmEtaleDerivedTwoMorphism hX hF y).app K := by
    intro u v w x y
    apply Iso.ext
    exact dmEtaleDerivedTwoMorphism_trans_app hX hF x y K
  have ts : ∀ {u v : StackInGroupoids.Hom F X} (x : Cell(F, X; u, v)),
      (dmEtaleDerivedTwoMorphism hX hF x.symm).app K =
        ((dmEtaleDerivedTwoMorphism hX hF x).app K).symm := by
    intro u v x
    have h1 := tt x.symm x
    rw [Iso.symm_self_id] at h1
    have h2 : (dmEtaleDerivedTwoMorphism hX hF (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory v)).app K = Iso.refl _ := by
      apply Iso.ext
      exact dmEtaleDerivedTwoMorphism_refl_app hX hF v K
    rw [h2] at h1
    have h3 := congrArg (fun z => z ≪≫ ((dmEtaleDerivedTwoMorphism hX hF x).app K).symm) h1
    simpa only [Iso.refl_trans, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h3.symm
  rw [deltaIso_unit_iff hX hTX Hp Ha] at hδ
  have tu := congrArg (fun z => ((dmDerivedPullbackCompIso i (uF.vcomp p') hX hF hF).app K).symm ≪≫ z)
    (deltaIso_eqComp hX hF hF i K (Ep.trans Ea.symm))
  simp only [Iso.symm_self_id_assoc] at tu
  rw [deltaIso_unit_iff hF hTF Ep Ea, deltaIso_restrict i h p a p' a' before after hX hF hTX hTF
    hF hX K δ uF uX i cu, hδ, deltaIso_two, tu]
  have k : (dmEtaleDerivedTwoMorphism hX hF (pasteSquareCells before cu)).app K ≪≫
        (dmEtaleDerivedTwoMorphism hX hF
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i
            (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (Hp.trans Ha.symm)))).app K ≪≫
        ((dmEtaleDerivedTwoMorphism hX hF (pasteSquareCells after cu)).app K).symm =
      (dmEtaleDerivedTwoMorphism hX hF
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (congrArg (fun k => k.vcomp i) (Ep.trans Ea.symm)))).app K := by
    rw [← ts, ← tt, ← tt]
    congr 2
    have w : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (Hp.trans Ha.symm)) =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ Hp) ≪≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ Ha)).symm := by
      apply Iso.ext
      simp
    rw [w]
    generalize pasteSquareCells after cu = PA at hunit ⊢
    generalize pasteSquareCells before cu = PB at hunit ⊢
    have this := congrArg (fun z => z ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ Ha)).symm ≪≫
      PA.symm) hunit
    simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]
      using this
  rw [← k]
  simp only [Iso.trans_assoc]

end Laws

end HodgeAtoms
