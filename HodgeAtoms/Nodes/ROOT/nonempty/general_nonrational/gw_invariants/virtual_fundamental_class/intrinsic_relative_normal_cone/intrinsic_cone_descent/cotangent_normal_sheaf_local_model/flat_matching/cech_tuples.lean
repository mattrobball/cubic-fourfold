module
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_fibre_public.RelativeCechFibre
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
universe v w

theorem isEquivalence_iff_discrete_bijective {A B : Type*} [Category* A] [Category* B]
    [IsDiscrete A] [IsDiscrete B] (F : A ⥤ B) :
    F.IsEquivalence ↔ Function.Bijective F.obj := by
  constructor
  · intro h
    exact ⟨fun _ _ e => IsDiscrete.eq_of_hom (F.preimage (eqToHom e)),
      fun y => ⟨F.objPreimage y, IsDiscrete.eq_of_hom (F.objObjPreimageIso y).hom⟩⟩
  · intro h
    refine ⟨⟨fun {_ _ _ _} _ => Subsingleton.elim _ _⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro x y f
      exact ⟨eqToHom (h.1 (IsDiscrete.eq_of_hom f)), Subsingleton.elim _ _⟩
    · intro y
      obtain ⟨x, hx⟩ := h.2 y
      exact ⟨x, ⟨eqToIso hx⟩⟩

theorem cechTuple_ext {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    [IsDiscrete Z] {f : X ⥤ Z} {g : Y ⥤ Z} {x y : CategoricalPullback f g}
    (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y := by
  rcases x with ⟨x, u, a⟩
  rcases y with ⟨y, v, b⟩
  dsimp at h k
  subst y v
  have : a = b := Iso.ext (Subsingleton.elim _ _)
  rw [this]

/-- A Cartesian square of discrete fibres stays Cartesian on the indexed
families of atlas lifts over a single base point. -/
theorem cechTuple_isEquivalence
    {U V X Y L N : Type w} [Category.{v} U] [Category.{v} V] [Category.{v} X] [Category.{v} Y]
    [Category.{v} L] [Category.{v} N] [IsDiscrete U] [IsDiscrete V] [IsDiscrete X]
    [IsDiscrete Y] [IsDiscrete L] [IsDiscrete N]
    (I : Type) (a : U ⥤ X) (b : V ⥤ Y) (f : X ⥤ Y)
    (F : U ⥤ CategoricalPullback f b) (hF : F.IsEquivalence)
    (P : L ⥤ RelativeCechFibre (𝟭 X) a I) (hP : P.IsEquivalence)
    (Q : N ⥤ RelativeCechFibre (𝟭 Y) b I) (hQ : Q.IsEquivalence)
    (t : N ⥤ Y) (G : L ⥤ CategoricalPullback f t)
    (ha : ∀ u, (F.obj u).fst = a.obj u)
    (ht : ∀ y, (Q.obj y).fst = t.obj y)
    (hx : ∀ z, (G.obj z).fst = (P.obj z).fst)
    (hk : ∀ z i, (Q.obj (G.obj z).snd).snd i = (F.obj ((P.obj z).snd i)).snd) :
    G.IsEquivalence := by
  have piDisc (A : Type w) [Category.{v} A] [IsDiscrete A] : IsDiscrete (I → A) :=
    ⟨fun _ _ => ⟨fun _ _ => funext fun _ => Subsingleton.elim _ _⟩,
      fun {_ _} k => funext fun i => IsDiscrete.eq_of_hom (k i)⟩
  let := piDisc X
  let := piDisc Y
  let := piDisc U
  let := piDisc V
  have : IsDiscrete (RelativeCechFibre (𝟭 X) a I) :=
    inferInstanceAs (IsDiscrete (CategoricalPullback _ _))
  have : IsDiscrete (RelativeCechFibre (𝟭 Y) b I) :=
    inferInstanceAs (IsDiscrete (CategoricalPullback _ _))
  have hf := (isEquivalence_iff_discrete_bijective F).mp hF
  have hp := (isEquivalence_iff_discrete_bijective P).mp hP
  have hq := (isEquivalence_iff_discrete_bijective Q).mp hQ
  have px (z : L) (i : I) : (P.obj z).fst = a.obj ((P.obj z).snd i) :=
    IsDiscrete.eq_of_hom ((P.obj z).iso.hom i)
  rw [isEquivalence_iff_discrete_bijective]
  constructor
  · intro z w e
    have ex := (hx z).symm.trans ((congrArg CategoricalPullback.fst e).trans (hx w))
    apply hp.1
    refine cechTuple_ext ex (funext fun i => hf.1 (cechTuple_ext ?_ ?_))
    · rw [ha, ha, ← px, ← px, ex]
    · rw [← hk, ← hk, e]
  · intro y
    have lift (i : I) : ∃ u : U, a.obj u = y.fst ∧ (F.obj u).snd = (Q.obj y.snd).snd i := by
      have h : f.obj y.fst = b.obj ((Q.obj y.snd).snd i) :=
        (IsDiscrete.eq_of_hom y.iso.hom).trans ((ht y.snd).symm.trans
          (IsDiscrete.eq_of_hom ((Q.obj y.snd).iso.hom i)))
      obtain ⟨u, hu⟩ := hf.2 ⟨y.fst, (Q.obj y.snd).snd i, eqToIso h⟩
      exact ⟨u, (ha u).symm.trans (congrArg CategoricalPullback.fst hu),
        congrArg CategoricalPullback.snd hu⟩
    choose u hu hv using lift
    let x : RelativeCechFibre (𝟭 X) a I := ⟨y.fst, u, eqToIso (funext fun i => (hu i).symm)⟩
    obtain ⟨z, hz⟩ := hp.2 x
    have hfst : (G.obj z).fst = y.fst := (hx z).trans (congrArg CategoricalPullback.fst hz)
    refine ⟨z, cechTuple_ext hfst (hq.1 (cechTuple_ext ?_ (funext fun i => ?_)))⟩
    · rw [ht, ht, ← IsDiscrete.eq_of_hom (G.obj z).iso.hom, hfst, IsDiscrete.eq_of_hom y.iso.hom]
    · rw [hk, hz]
      exact hv i

end HodgeAtoms.Stack
