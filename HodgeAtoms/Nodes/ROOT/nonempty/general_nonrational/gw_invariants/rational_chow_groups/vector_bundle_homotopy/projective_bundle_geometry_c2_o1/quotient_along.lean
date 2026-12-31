module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.pullback_comparisons

public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For `q : π^* A ⟶ O` on `P` over `T`, the pullback of `q` along `f : Y ⟶ P`, written over
`p = f ≫ π`. -/
noncomputable def quotientAlong {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules} {O : P.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) {Y : Scheme.{u}}
    (f : Y ⟶ P) (p : Y ⟶ T) (h : f ≫ π = p) :
    (Scheme.Modules.pullback p).obj A ⟶ (Scheme.Modules.pullback f).obj O :=
  (Scheme.Modules.pullbackCongr h.symm).hom.app A ≫
    (Scheme.Modules.pullbackComp f π).inv.app A ≫ (Scheme.Modules.pullback f).map q

/-- The three factors of `quotientAlong`. -/
theorem quotientAlong_def {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules} {O : P.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) {Y : Scheme.{u}}
    (f : Y ⟶ P) (p : Y ⟶ T) (h : f ≫ π = p) :
    quotientAlong q f p h = (Scheme.Modules.pullbackCongr h.symm).hom.app A ≫
      (Scheme.Modules.pullbackComp f π).inv.app A ≫ (Scheme.Modules.pullback f).map q := (rfl)

/-- `quotientAlong` over `f ≫ π` itself. -/
theorem quotientAlong_rfl {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules} {O : P.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) {Y : Scheme.{u}} (f : Y ⟶ P) :
    quotientAlong q f (f ≫ π) rfl =
      (Scheme.Modules.pullbackComp f π).inv.app A ≫ (Scheme.Modules.pullback f).map q := by
  unfold quotientAlong
  exact (congrArg (· ≫ _) (pullbackCongr_hom_app_self _ _)).trans (Category.id_comp _)

/-- The pulled-back quotient, recovered from `quotientAlong`. -/
theorem quotientAlong_unfold {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules} {O : P.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) {Y : Scheme.{u}}
    (f : Y ⟶ P) (p : Y ⟶ T) (h : f ≫ π = p) :
    (Scheme.Modules.pullbackComp f π).hom.app A ≫
        (Scheme.Modules.pullbackCongr h).hom.app A ≫ quotientAlong q f p h =
      (Scheme.Modules.pullback f).map q := by
  subst h
  rw [quotientAlong_rfl]
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (pullbackCongr_hom_app_self _ _)).trans
    (Category.id_comp _))).trans ?_
  exact Iso.hom_inv_id_app_assoc _ _ _

/-- Replacing the base map by an equal one. -/
theorem quotientAlong_base {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules} {O : P.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) {Y : Scheme.{u}}
    (f : Y ⟶ P) {p p' : Y ⟶ T} (hp : p = p') (h : f ≫ π = p) :
    quotientAlong q f p h =
      (Scheme.Modules.pullbackCongr hp).hom.app A ≫ quotientAlong q f p' (h.trans hp) := by
  subst hp
  exact ((congrArg (· ≫ _) (pullbackCongr_hom_app_self _ _)).trans (Category.id_comp _)).symm

/-- Replacing the morphism by an equal one. -/
theorem quotientAlong_map {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules} {O : P.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) {Y : Scheme.{u}}
    {f f' : Y ⟶ P} (hf : f = f') (p : Y ⟶ T) (h : f ≫ π = p) :
    quotientAlong q f p h ≫ (Scheme.Modules.pullbackCongr hf).hom.app O =
      quotientAlong q f' p (hf ▸ h) := by
  subst hf
  exact (congrArg (_ ≫ ·) (pullbackCongr_hom_app_self _ _)).trans (Category.comp_id _)

/-- Pulling back `quotientAlong` along `ι` gives `quotientAlong` of the composite. -/
theorem quotientAlong_pullback {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules} {O : P.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) {W Y : Scheme.{u}} (ι : W ⟶ Y)
    (f : Y ⟶ P) (p : Y ⟶ T) (h : f ≫ π = p) :
    (Scheme.Modules.pullback ι).map (quotientAlong q f p h) ≫
        (Scheme.Modules.pullbackComp ι f).hom.app O =
      (Scheme.Modules.pullbackComp ι p).hom.app A ≫
        quotientAlong q (ι ≫ f) (ι ≫ p) (by rw [Category.assoc, h]) := by
  subst h
  have h1 := Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
    ι f π (rfl : ι ≫ f = ι ≫ f) A
  have hnat := (Scheme.Modules.pullbackComp ι f).hom.naturality q
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnat
  rw [pullbackCongr_hom_app_self] at h1
  have h1' := h1.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  rw [quotientAlong_rfl q f]
  unfold quotientAlong
  rw [Functor.map_comp]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1'.symm).trans ?_)))
  simp only [Category.assoc]

/-- `quotientAlong` is an epimorphism when `q` is. -/
theorem quotientAlong_epi {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules} {O : P.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) [Epi q] {Y : Scheme.{u}}
    (f : Y ⟶ P) (p : Y ⟶ T) (h : f ≫ π = p) : Epi (quotientAlong q f p h) := by
  subst h
  rw [quotientAlong_rfl]
  have h2 : IsIso ((Scheme.Modules.pullbackComp f π).inv.app A) :=
    Iso.isIso_hom ((Scheme.Modules.pullbackComp f π).symm.app A)
  have h3 : Epi ((Scheme.Modules.pullback f).map q) := Functor.map_epi _ _
  exact epi_comp' (IsIso.epi_of_iso _) h3

/-- A base change identity along `g : P' ⟶ P` over `j` gives one along `f ≫ g`. -/
theorem quotientAlong_comp_baseChange {T U P P' : Scheme.{u}} {π : P ⟶ T} {π' : P' ⟶ U} {A : T.Modules}
    {A' : U.Modules} {O : P.Modules} {O' : P'.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) (q' : (Scheme.Modules.pullback π').obj A' ⟶ O')
    (j : U ⟶ T) (r : (Scheme.Modules.pullback j).obj A ⟶ A')
    (g : P' ⟶ P) (w : g ≫ π = π' ≫ j) (ψ : (Scheme.Modules.pullback g).obj O ≅ O')
    (hψ : quotientAlong q g (π' ≫ j) w ≫ ψ.hom =
      (Scheme.Modules.pullbackComp π' j).inv.app A ≫ (Scheme.Modules.pullback π').map r ≫ q')
    {Y : Scheme.{u}} (f : Y ⟶ P') (p : Y ⟶ U) (hf : f ≫ π' = p) (hfg : (f ≫ g) ≫ π = p ≫ j) :
    ∃ β : (Scheme.Modules.pullback (f ≫ g)).obj O ≅ (Scheme.Modules.pullback f).obj O',
      quotientAlong q (f ≫ g) (p ≫ j) hfg ≫ β.hom =
        (Scheme.Modules.pullbackComp p j).inv.app A ≫
          (Scheme.Modules.pullback p).map r ≫ quotientAlong q' f p hf := by
  subst hf
  refine ⟨((Scheme.Modules.pullbackComp f g).app O).symm ≪≫
    (Scheme.Modules.pullback f).mapIso ψ, ?_⟩
  have h2 := quotientAlong_pullback q f g (π' ≫ j) w
  have h3 : (Scheme.Modules.pullback f).map (quotientAlong q g (π' ≫ j) w) ≫
        (Scheme.Modules.pullback f).map ψ.hom =
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp π' j).inv.app A) ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback π').map r) ≫
        (Scheme.Modules.pullback f).map q' := by
    rw [← Functor.map_comp, hψ, Functor.map_comp, Functor.map_comp]
  have h4 : quotientAlong q (f ≫ g) (f ≫ π' ≫ j) (by rw [Category.assoc, w]) ≫
        (Scheme.Modules.pullbackComp f g).inv.app O ≫
        (Scheme.Modules.pullback f).map ψ.hom =
      (Scheme.Modules.pullbackComp f (π' ≫ j)).inv.app A ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp π' j).inv.app A) ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback π').map r) ≫
        (Scheme.Modules.pullback f).map q' := by
    apply (cancel_epi ((Scheme.Modules.pullbackComp f (π' ≫ j)).app A).hom).mp
    refine Eq.trans ?_
      (Iso.hom_inv_id_app_assoc (Scheme.Modules.pullbackComp f (π' ≫ j)) A _).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2.symm).trans
      ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (Iso.hom_inv_id_app_assoc (Scheme.Modules.pullbackComp f g)
      O _)).trans h3
  have hnat := (Scheme.Modules.pullbackComp f π').inv.naturality r
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnat
  have h5 : (Scheme.Modules.pullbackComp (f ≫ π') j).inv.app A ≫
        (Scheme.Modules.pullback (f ≫ π')).map r ≫
        quotientAlong q' f (f ≫ π') rfl =
      (Scheme.Modules.pullbackComp (f ≫ π') j).inv.app A ≫
        (Scheme.Modules.pullbackComp f π').inv.app ((Scheme.Modules.pullback j).obj A) ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback π').map r) ≫
        (Scheme.Modules.pullback f).map q' := by
    rw [quotientAlong_rfl]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hnat).trans (Category.assoc _ _ _)))
  have h6 := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app f π' j A
  rw [quotientAlong_base q (f ≫ g) (Category.assoc f π' j)]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Category.assoc]
  rw [h4, h5, reassoc_of% h6]
  have h7 : ∀ {A B : Scheme.{u}} {a b : A ⟶ B} (e₁ : a = b) (e₂ : b = a) (N : B.Modules)
      {Z : A.Modules} (k : (Scheme.Modules.pullback a).obj N ⟶ Z),
      (Scheme.Modules.pullbackCongr e₁).hom.app N ≫ eqToHom (by rw [e₂]) ≫ k = k := by
    intro A B a b e₁ e₂ N Z k
    subst e₁
    simp [Scheme.Modules.pullbackCongr]
  exact h7 _ (Category.assoc f π' j).symm A _

/-- A base change identity over the identity of `T`, with the unit comparison removed. -/
theorem quotientAlong_of_id {T P P' : Scheme.{u}} {π : P ⟶ T} {π' : P' ⟶ T} {A A' : T.Modules}
    {O : P.Modules} {O' : P'.Modules} (q : (Scheme.Modules.pullback π).obj A ⟶ O)
    (q' : (Scheme.Modules.pullback π').obj A' ⟶ O') (τ : A ⟶ A')
    (τpb : (Scheme.Modules.pullback (𝟙 T)).obj A ⟶ A')
    (hτ : τpb = (Scheme.Modules.pullbackId T).hom.app A ≫ τ) (e : P' ⟶ P)
    (w : e ≫ π = π' ≫ 𝟙 T) (hπ : e ≫ π = π')
    (ψ : (Scheme.Modules.pullback e).obj O ⟶ O')
    (hψ : quotientAlong q e (π' ≫ 𝟙 T) w ≫ ψ =
      (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app A ≫
        (Scheme.Modules.pullback π').map τpb ≫ q') :
    quotientAlong q e π' hπ ≫ ψ = (Scheme.Modules.pullback π').map τ ≫ q' :=
  comp_eq_of_pullbackComp_id π' τpb τ hτ _ _
    (quotientAlong_base q e (Category.comp_id π') w) ψ _ hψ

/-- When `M` is trivial, `δ ≫ (t ⊗ 𝟙)` factors through the quotient of `P'`, where `t` is the
quotient of `P` pulled back along `e : P' ⟶ P`. -/
theorem quotientAlong_factor_of_trivial {T P P' : Scheme.{u}} {π : P ⟶ T} {π' : P' ⟶ T}
    {A M : T.Modules} {O : P.Modules} {O' : P'.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O)
    (q' : (Scheme.Modules.pullback π').obj (A ⊗ M) ⟶ O') (v : 𝟙_ T.Modules ≅ M)
    (e : P' ⟶ P) (hπ : e ≫ π = π') (Ψ : (Scheme.Modules.pullback e).obj O ≅ O')
    (h : quotientAlong q e π' hπ ≫ Ψ.hom = (Scheme.Modules.pullback π').map
      ((ρ_ A).symm ≪≫ MonoidalCategory.whiskerLeftIso A v).hom ≫ q') :
    ∃ h' : O' ⟶ (Scheme.Modules.pullback e).obj O ⊗ (Scheme.Modules.pullback π').obj M,
      q' ≫ h' = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π') A M ≫
        (quotientAlong q e π' hπ ⊗ₘ 𝟙 ((Scheme.Modules.pullback π').obj M)) := by
  obtain ⟨k, hk⟩ := oplax_δ_tensor_unit_factor (Scheme.Modules.pullback π') v
    (quotientAlong q e π' hπ)
  exact exists_comp_eq_of_quotient_iso ((Scheme.Modules.pullback π').mapIso
    ((ρ_ A).symm ≪≫ MonoidalCategory.whiskerLeftIso A v)) _ q' Ψ h k _ hk

end HodgeAtoms.Stack
