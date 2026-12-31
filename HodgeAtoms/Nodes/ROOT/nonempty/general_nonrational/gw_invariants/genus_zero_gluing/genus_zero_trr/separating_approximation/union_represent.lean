module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.AlgebraicGeometry.Sites.Representability
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- A Zariski sheaf covered by two representable subfunctors cutting out open subschemes on tests is representable. -/
theorem schemeOpenUnion_represent (P : SchemePresheaf.{0})
    (hP : Presieve.IsSheaf Scheme.fppfTopology P)
    (U : Bool → Scheme.{0}) (a : ∀ i, P.obj (op (U i)))
    (hinj : ∀ (i : Bool) (T : Scheme.{0}) (g h : T ⟶ U i),
      P.map g.op (a i) = P.map h.op (a i) → g = h)
    (ho : ∀ (T : Scheme.{0}) (x : P.obj (op T)), ∃ O : Bool → T.Opens,
      (O false ⊔ O true = ⊤) ∧ ∀ (i : Bool) (S : Scheme.{0}) (s : S ⟶ T),
        (∃ g : S ⟶ U i, P.map g.op (a i) = P.map s.op x) ↔
          ∃ v : S ⟶ (O i).toScheme, v ≫ (O i).ι = s) :
    P.IsRepresentable := by
  let F : Sheaf Scheme.zariskiTopology (Type 0) := ⟨P, (isSheaf_iff_isSheaf_of_type _ _).mpr
    (fun ⦃_⦄ _ h => hP _ (Scheme.zariskiTopology_le_fppfTopology _ h))⟩
  let f : (i : Bool) → yoneda.obj (U i) ⟶ F.obj := fun i => yonedaEquiv.symm (a i)
  have hf (i : Bool) : IsOpenImmersion.presheaf (f i) := by
    refine MorphismProperty.relative.of_exists (fun T g => ?_)
    obtain ⟨O,_,hO⟩ := ho T (yonedaEquiv g)
    obtain ⟨c,hc⟩ := (hO i _ (O i).ι).mpr ⟨𝟙 _, Category.id_comp _⟩
    have comm {S : Scheme.{0}} (v : S ⟶ (O i).toScheme) :
        P.map (v ≫ c).op (a i) = P.map (v ≫ (O i).ι).op (yonedaEquiv g) := by
      simp only [op_comp, Functor.map_comp, types_comp_apply, hc]
    refine ⟨(O i).toScheme, yoneda.map c, (O i).ι,
      IsPullback.of_forall_isPullback_app (fun V => ?_), inferInstance⟩
    rw [Types.isPullback_iff]
    refine ⟨?_, fun d d' ⟨_, h⟩ => (cancel_mono (O i).ι).1 h, fun e s h => ?_⟩
    · apply ConcreteCategory.hom_ext
      intro d
      simp only [types_comp_apply, yoneda_map_app]
      rw [← map_yonedaEquiv g]
      exact comm d
    · replace h : (f i).app V e = g.app V s := h
      rw [← map_yonedaEquiv g] at h
      obtain ⟨v,hv⟩ := (hO i V.unop s).mp ⟨e,h⟩
      refine ⟨v, hinj i V.unop (v ≫ c) e ?_, hv⟩
      exact (comm v).trans (by rw [hv]; exact h.symm)
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := by
    refine ⟨fun {T} x => ?_⟩
    obtain ⟨O,hcov,hO⟩ := ho T x
    rw [Scheme.mem_grothendieckTopology_iff]
    refine ⟨Scheme.Cover.mkOfCovers Bool (fun i => (O i).toScheme) (fun i => (O i).ι)
      (fun t => ?_), ?_⟩
    · have ht : t ∈ O false ⊔ O true := by rw [hcov]; trivial
      rcases ht with ht | ht
      · exact ⟨false, ⟨t,ht⟩, rfl⟩
      · exact ⟨true, ⟨t,ht⟩, rfl⟩
    · rintro V g ⟨i⟩
      obtain ⟨c,hc⟩ := (hO i _ (O i).ι).mpr ⟨𝟙 _, Category.id_comp _⟩
      refine ⟨(Sigma.ι (fun i => yoneda.obj (U i)) i).app _ c, ?_⟩
      exact (congrArg (fun φ : yoneda.obj (U i) ⟶ F.obj => φ.app (op (O i).toScheme) c)
        (Sigma.ι_comp_desc f i)).trans hc
  exact Scheme.LocalRepresentability.isRepresentable (F := F) hf

end HodgeAtoms.Stack
