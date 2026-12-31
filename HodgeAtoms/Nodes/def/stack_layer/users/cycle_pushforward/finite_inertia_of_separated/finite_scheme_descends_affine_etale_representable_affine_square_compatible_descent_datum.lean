module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Descent.Affine
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- The isomorphism with the pullback of a presheaf induces a descent datum on the representing
scheme, and its map to the presheaf is invariant under the descent action. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_descends_affine_etale.representable.affine_square_compatible.descent_datum"]
theorem finite_scheme_descends_affine_etale_representable_affine_square_compatible_descent_datum
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (q : F ⟶ yoneda.obj E)
    (U : E.Opens) (V : Scheme.{u}) (v : V ⟶ U)
    (Z : Scheme.{u}) (f : Z ⟶ V)
    (iso : yoneda.obj Z ≅ pullback q
      (yoneda.map (v ≫ Scheme.Opens.ι U)))
    (hcompat : iso.hom ≫ pullback.snd q
      (yoneda.map (v ≫ Scheme.Opens.ι U)) = yoneda.map f) :
    ∃ D : TauCeti.DescentDatum v (Over.mk f),
      yoneda.map D.act ≫ (iso.hom ≫ pullback.fst q
        (yoneda.map (v ≫ Scheme.Opens.ι U))) =
        yoneda.map (pullback.snd v (f ≫ v)) ≫
          (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))) := by
  classical
  have hθq : (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))) ≫ q
      = yoneda.map (f ≫ (v ≫ Scheme.Opens.ι U)) := by
    rw [Category.assoc, pullback.condition (f := q) (g := yoneda.map (v ≫ Scheme.Opens.ι U)),
      ← Category.assoc, hcompat, ← Functor.map_comp]
  have huu : pullback.snd v (f ≫ v) ≫ (f ≫ v) = pullback.fst v (f ≫ v) ≫ v :=
    (pullback.condition (f := v) (g := f ≫ v)).symm
  have key : pullback.snd v (f ≫ v) ≫ (f ≫ (v ≫ Scheme.Opens.ι U))
      = pullback.fst v (f ≫ v) ≫ (v ≫ Scheme.Opens.ι U) := by
    rw [← Category.assoc f v (Scheme.Opens.ι U),
      ← Category.assoc (pullback.snd v (f ≫ v)) (f ≫ v) (Scheme.Opens.ι U), huu,
      ← Category.assoc]
  set σ := pullback.lift (yoneda.map (pullback.snd v (f ≫ v)) ≫
      (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))))
             (yoneda.map (pullback.fst v (f ≫ v)))
    (by
      rw [Category.assoc, hθq, ← Functor.map_comp, ← Functor.map_comp, key]) with hσ
  have hσ_fst : σ ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U)) =
      yoneda.map (pullback.snd v (f ≫ v)) ≫
        (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))) :=
    pullback.lift_fst _ _ _
  have hσ_snd : σ ≫ pullback.snd q (yoneda.map (v ≫ Scheme.Opens.ι U))
      = yoneda.map (pullback.fst v (f ≫ v)) := pullback.lift_snd _ _ _
  have hinvθ : iso.inv ≫ (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U)))
      = pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U)) := by
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  set act := Yoneda.fullyFaithful.preimage (σ ≫ iso.inv) with hact
  have hyact : yoneda.map act = σ ≫ iso.inv := Yoneda.fullyFaithful.map_preimage _
  have act_hom : act ≫ f = pullback.fst v (f ≫ v) := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hyact, ← hcompat, Category.assoc σ iso.inv,
      ← Category.assoc iso.inv iso.hom, Iso.inv_hom_id, Category.id_comp, hσ_snd]
  have huact : act ≫ (f ≫ v) = pullback.fst v (f ≫ v) ≫ v := by
    rw [← Category.assoc, act_hom]
  have lift_act : pullback.lift f (𝟙 Z) (by rw [Category.id_comp]) ≫ act = 𝟙 Z := by
    have h₁ : yoneda.map (pullback.lift f (𝟙 Z) (by rw [Category.id_comp])) ≫ σ = iso.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, hσ_fst, ← Category.assoc, ← Functor.map_comp, pullback.lift_snd,
          CategoryTheory.Functor.map_id yoneda Z, Category.id_comp]
      · rw [Category.assoc, hσ_snd, ← Functor.map_comp, pullback.lift_fst, ← hcompat]
    apply yoneda.map_injective
    rw [Functor.map_comp, hyact, ← Category.assoc, h₁, Iso.hom_inv_id]
    simp
  have act_assoc : pullback.lift (pullback.fst v (pullback.fst v (f ≫ v) ≫ v))
        (pullback.snd v (pullback.fst v (f ≫ v) ≫ v) ≫ act)
        (by rw [Category.assoc, huact]; exact pullback.condition) ≫ act =
      pullback.lift (pullback.fst v (pullback.fst v (f ≫ v) ≫ v))
        (pullback.snd v (pullback.fst v (f ≫ v) ≫ v) ≫ pullback.snd v (f ≫ v))
        (by
          rw [Category.assoc, ← pullback.condition (f := v) (g := f ≫ v)]
          exact pullback.condition) ≫ act := by
    set D := pullback.lift (pullback.fst v (pullback.fst v (f ≫ v) ≫ v))
      (pullback.snd v (pullback.fst v (f ≫ v) ≫ v) ≫ act)
      (by rw [Category.assoc, huact]; exact pullback.condition) with hDdef
    set B := pullback.lift (pullback.fst v (pullback.fst v (f ≫ v) ≫ v))
      (pullback.snd v (pullback.fst v (f ≫ v) ≫ v) ≫ pullback.snd v (f ≫ v))
      (by
        rw [Category.assoc, ← pullback.condition (f := v) (g := f ≫ v)]
        exact pullback.condition) with hBdef
    have hDact : D ≫ pullback.snd v (f ≫ v)
        = pullback.snd v (pullback.fst v (f ≫ v) ≫ v) ≫ act :=
      pullback.lift_snd _ _ _
    have hBsnd : B ≫ pullback.snd v (f ≫ v)
        = pullback.snd v (pullback.fst v (f ≫ v) ≫ v) ≫ pullback.snd v (f ≫ v) :=
      pullback.lift_snd _ _ _
    have hDfst : D ≫ pullback.fst v (f ≫ v) = pullback.fst v (pullback.fst v (f ≫ v) ≫ v) :=
      pullback.lift_fst _ _ _
    have hBfst : B ≫ pullback.fst v (f ≫ v) = pullback.fst v (pullback.fst v (f ≫ v) ≫ v) :=
      pullback.lift_fst _ _ _
    have hactθ : yoneda.map act ≫
        (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))) =
        yoneda.map (pullback.snd v (f ≫ v)) ≫
          (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))) := by
      rw [hyact, Category.assoc, hinvθ, hσ_fst]
    have keyl : yoneda.map D ≫ σ = yoneda.map B ≫ σ := by
      apply pullback.hom_ext
      · rw [Category.assoc (yoneda.map D) σ (pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))),
          Category.assoc (yoneda.map B) σ (pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))),
          hσ_fst,
          ← Category.assoc (yoneda.map D) (yoneda.map (pullback.snd v (f ≫ v)))
            (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))),
          ← Category.assoc (yoneda.map B) (yoneda.map (pullback.snd v (f ≫ v)))
            (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))),
          ← Functor.map_comp, ← Functor.map_comp, hDact, hBsnd,
          Functor.map_comp yoneda _ act, Functor.map_comp yoneda _ (pullback.snd v (f ≫ v)),
          Category.assoc (yoneda.map (pullback.snd v (pullback.fst v (f ≫ v) ≫ v)))
            (yoneda.map act)
            (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))),
          Category.assoc (yoneda.map (pullback.snd v (pullback.fst v (f ≫ v) ≫ v)))
            (yoneda.map (pullback.snd v (f ≫ v)))
            (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))),
          hactθ]
      · rw [Category.assoc, Category.assoc, hσ_snd, ← Functor.map_comp,
          ← Functor.map_comp, hDfst, hBfst]
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, hyact, ← Category.assoc, ← Category.assoc,
      keyl]
  let DD : TauCeti.DescentDatum v (Over.mk f) :=
    ⟨act, act_hom, lift_act, act_assoc⟩
  have hactθ : yoneda.map act ≫
      (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))) =
      yoneda.map (pullback.snd v (f ≫ v)) ≫
        (iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))) := by
    rw [hyact, Category.assoc, hinvθ, hσ_fst]
  exact ⟨DD, hactθ⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
