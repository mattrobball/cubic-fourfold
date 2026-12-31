module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

/-- The functor from the universe-lifted opens of a scheme to its small étale site that sends an open to the associated open immersion is representably flat. -/
@[blueprint "etale_zariski_open_inclusion_flat"]
theorem etaleZariskiOpenInclusion_flat (X : Scheme.{u}) :
    let Y := (schemeStack X).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    RepresentablyFlat (e.inverse ⋙ G) := by
  refine ⟨?_⟩
  intro E
  let Y : SchPseudofunctor.{u} := (schemeStack X).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G : X.Opens ⥤ AlgebraicSpaceEtaleObject Y :=
    zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let F := e.inverse ⋙ G
  let T := G.obj ⊤
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : Y.obj ⟨C⟩), Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  let isoOf : ∀ {C : Scheme.{u}ᵒᵖ} {M N : Y.obj ⟨C⟩},
      pt (yoneda.obj X) (T := C.unop) M = pt (yoneda.obj X) (T := C.unop) N → (M ≅ N) :=
    fun {C M N} h =>
      ⟨homOfEq _ h, homOfEq _ h.symm, (hsub _ _ _).elim _ _, (hsub _ _ _).elim _ _⟩
  have hterm : IsTerminal T := by
    have hchart : ∀ (C : Scheme.{u}ᵒᵖ) (y : C.unop ⟶ X),
        pt (yoneda.obj X) (T := C.unop)
          ((chart.v.app ⟨C⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (C.unop ⟶ X)) from ⟨⟨y⟩⟩)) = y := by
      intro C y
      change y ≫ 𝟙 X = y
      exact Category.comp_id y
    have hT : ∀ (C : Scheme.{u}ᵒᵖ) (z : C.unop ⟶ ((⊤ : X.Opens) : Scheme.{u})),
        pt (yoneda.obj X) (T := C.unop)
          ((T.v.app ⟨C⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (C.unop ⟶ ((⊤ : X.Opens) : Scheme.{u}))) from ⟨⟨z⟩⟩)) = z ≫ (⊤ : X.Opens).ι := by
      intro C z
      change (z ≫ (⊤ : X.Opens).ι) ≫ 𝟙 X = z ≫ (⊤ : X.Opens).ι
      exact Category.comp_id _
    have hrange : ∀ (W : Scheme.{u}) (g : W ⟶ X),
        Set.range ⇑g ⊆ Set.range ⇑(⊤ : X.Opens).ι := by
      intro W g y _
      exact ⟨⟨y, Set.mem_univ y⟩, by simp [Scheme.Opens.ι_apply]⟩
    let phi : ∀ (A : AlgebraicSpaceEtaleObject Y), A.V ⟶ T.V := fun A => ⟨{
      app := fun C => TypeCat.ofHom (fun x =>
        IsOpenImmersion.lift (⊤ : X.Opens).ι
          (pt (yoneda.obj X) (T := C.unop)
            ((A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))))
          (hrange _ _))
      naturality := by
        intro C C' u
        ext x
        have hnat : pt (yoneda.obj X)
              ((A.v.app ⟨C'⟩).toFunctor.obj (ULift.up (Discrete.mk (A.V.obj.map u x)))) =
            u.unop ≫ pt (yoneda.obj X)
              ((A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
          have h := hom_eq (yoneda.obj X)
            ((A.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
          exact h
        have hmono : CategoryTheory.Mono (⊤ : X.Opens).ι := inferInstance
        change IsOpenImmersion.lift (⊤ : X.Opens).ι
              (pt (yoneda.obj X)
                ((A.v.app ⟨C'⟩).toFunctor.obj (ULift.up (Discrete.mk (A.V.obj.map u x))))) _ =
            u.unop ≫ IsOpenImmersion.lift (⊤ : X.Opens).ι
              (pt (yoneda.obj X)
                ((A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) _
        exact hmono.right_cancellation _ _ (by
          rw [IsOpenImmersion.lift_fac, Category.assoc, IsOpenImmersion.lift_fac, hnat]) }⟩
    refine IsTerminal.ofUniqueHom (fun A => EtaleSiteHom.ofComponents (phi A)
      (fun C x => isoOf (by
        have h1 := hT C ((phi A).hom.app C x)
        have h2 : (phi A).hom.app C x ≫ (⊤ : X.Opens).ι =
            pt (yoneda.obj X) ((A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) :=
          IsOpenImmersion.lift_fac _ _ _
        exact h2.symm.trans h1.symm))
      (fun _ _ => (hsub _ _ _).elim _ _)) ?_
    intro A f
    have hφ : f.φ = phi A := by
      apply ObjectProperty.hom_ext
      ext C x
      have hpt : pt (yoneda.obj X) ((A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
          f.φ.hom.app C x ≫ (⊤ : X.Opens).ι := by
        have h1 := hT C (f.φ.hom.app C x)
        have h2 := hom_eq (yoneda.obj X) (f.α C x).hom
        rw [h1] at h2
        exact h2
      have hfac : (phi A).hom.app C x ≫ (⊤ : X.Opens).ι =
          pt (yoneda.obj X) ((A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) :=
        IsOpenImmersion.lift_fac _ _ _
      have hmono : CategoryTheory.Mono (⊤ : X.Opens).ι := inferInstance
      change f.φ.hom.app C x = (phi A).hom.app C x
      exact hmono.right_cancellation _ _ (by rw [hfac, hpt])
    exact EtaleSiteHom.ext_α hφ (fun C x => by
      rcases f with ⟨φ, iso⟩
      dsimp at hφ
      subst hφ
      exact heq_of_eq ((hsub _ _ _).elim _ _))
  let W : StructuredArrow E F := StructuredArrow.mk (hterm.from E)
  have hTG : ∀ (W : X.Opens) (C : Scheme.{u}ᵒᵖ) (z : C.unop ⟶ ((W : X.Opens) : Scheme.{u})),
      pt (yoneda.obj X) (T := C.unop)
        (((G.obj W).v.app ⟨C⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (C.unop ⟶ ((W : X.Opens) : Scheme.{u}))) from ⟨⟨z⟩⟩)) = z ≫ W.ι := by
    intro W C z
    change (z ≫ W.ι) ≫ 𝟙 X = z ≫ W.ι
    exact Category.comp_id _
  have hrangeι : ∀ (U : X.Opens), Set.range ⇑U.ι = (U : Set X) := by
    intro U
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      exact ⟨⟨y, hy⟩, by simp [Scheme.Opens.ι_apply]⟩
  -- a map of spaces compatible with the points underlies a map of the étale site
  have hlift : ∀ (U : X.Opens) (φ : E.V ⟶ (G.obj U).V),
      (∀ (C : Scheme.{u}ᵒᵖ) (x : E.V.obj.obj C),
        (show C.unop ⟶ (U : Scheme.{u}) from φ.hom.app C x) ≫ U.ι =
          pt (yoneda.obj X) (T := C.unop)
            ((E.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) →
      ∃ psi : E ⟶ G.obj U, psi.φ = φ := by
    intro U φ hφ
    exact ⟨EtaleSiteHom.ofComponents φ
      (fun C x => isoOf ((hφ C x).symm.trans (hTG U C (φ.hom.app C x)).symm))
      (fun _ _ => (hsub _ _ _).elim _ _), rfl⟩
  exact { cone_objs := fun A B => by
            let W1 : X.Opens := AsSmall.down.obj A.right
            let W2 : X.Opens := AsSmall.down.obj B.right
            let Wi : X.Opens := W1 ⊓ W2
            have hrangeWiAux : ∀ (C : Scheme.{u}ᵒᵖ)
                (x : (E.V.obj.obj C)) (g : C.unop ⟶ X), g = pt (yoneda.obj X)
                  ((E.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) →
                  Set.range ⇑g ⊆ Set.range ⇑Wi.ι := by
              intro C x g hg
              have hA : g = (A.hom.φ.hom.app C x) ≫ W1.ι := by
                rw [hg]
                have h1 := hTG W1 C (A.hom.φ.hom.app C x)
                have h2 := hom_eq (yoneda.obj X) (A.hom.α C x).hom
                exact h2.trans h1
              have hB : g = (B.hom.φ.hom.app C x) ≫ W2.ι := by
                rw [hg]
                have h1 := hTG W2 C (B.hom.φ.hom.app C x)
                have h2 := hom_eq (yoneda.obj X) (B.hom.α C x).hom
                exact h2.trans h1
              rw [hrangeι Wi]
              intro y hy
              obtain ⟨c, rfl⟩ := hy
              have h1W : (g c : X) ∈ (W1 : Set X) := by
                rw [← hrangeι W1]
                rw [hA]
                exact Set.mem_range_self _
              have h2W : (g c : X) ∈ (W2 : Set X) := by
                rw [← hrangeι W2]
                rw [hB]
                exact Set.mem_range_self _
              exact ⟨h1W, h2W⟩
            let psi_phi : E.V ⟶ (G.obj Wi).V := ⟨{
              app := fun C => TypeCat.ofHom (fun x =>
                IsOpenImmersion.lift Wi.ι
                  (pt (yoneda.obj X)
                    ((E.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))))
                  (hrangeWiAux C x _ rfl))
              naturality := by
                intro C C' u
                ext x
                have hnat : pt (yoneda.obj X)
                      ((E.v.app ⟨C'⟩).toFunctor.obj (ULift.up (Discrete.mk (E.V.obj.map u x)))) =
                    u.unop ≫ pt (yoneda.obj X)
                      ((E.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
                  have h := hom_eq (yoneda.obj X)
                    ((E.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
                  exact h
                have hmono : CategoryTheory.Mono Wi.ι := inferInstance
                change IsOpenImmersion.lift Wi.ι
                      (pt (yoneda.obj X)
                        ((E.v.app ⟨C'⟩).toFunctor.obj (ULift.up (Discrete.mk (E.V.obj.map u x))))) _ =
                    u.unop ≫ IsOpenImmersion.lift Wi.ι
                      (pt (yoneda.obj X)
                        ((E.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) _
                exact hmono.right_cancellation _ _ (by
                  rw [IsOpenImmersion.lift_fac, Category.assoc, IsOpenImmersion.lift_fac, hnat]) }⟩
            obtain ⟨psi, hpsiφ⟩ := hlift Wi psi_phi (fun C x => IsOpenImmersion.lift_fac _ _ _)
            have hcompatA : psi ≫ G.map (homOfLE (inf_le_left : Wi ≤ W1)) = A.hom := by
              set f := psi ≫ G.map (homOfLE (inf_le_left : Wi ≤ W1)) with hf
              set g := A.hom with hg
              have hφ : f.φ = g.φ := by
                apply ObjectProperty.hom_ext
                ext C x
                have hfac : (X.homOfLE (inf_le_left : Wi ≤ W1)) ≫ W1.ι = Wi.ι :=
                  IsOpenImmersion.lift_fac _ _ _
                have hpsi : psi_phi.hom.app C x ≫ Wi.ι =
                    pt (yoneda.obj X) ((E.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) :=
                  IsOpenImmersion.lift_fac _ _ _
                have hA : A.hom.φ.hom.app C x ≫ W1.ι =
                    pt (yoneda.obj X) ((E.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
                  have h1 := hTG W1 C (A.hom.φ.hom.app C x)
                  have h2 := hom_eq (yoneda.obj X) (A.hom.α C x).hom
                  exact (h2.trans h1).symm
                have hmono : CategoryTheory.Mono W1.ι := inferInstance
                change (psi.φ.hom.app C x) ≫ (X.homOfLE (inf_le_left : Wi ≤ W1)) =
                  A.hom.φ.hom.app C x
                rw [hpsiφ]
                exact hmono.right_cancellation _ _ (by
                  rw [Category.assoc, hfac, hpsi, hA])
              exact EtaleSiteHom.ext_α hφ (fun C x => by
                rcases f with ⟨φ1, iso1⟩
                rcases g with ⟨φ2, iso2⟩
                dsimp at hφ
                subst hφ
                exact heq_of_eq ((hsub _ _ _).elim _ _))
            have hcompatB : psi ≫ G.map (homOfLE (inf_le_right : Wi ≤ W2)) = B.hom := by
              set f := psi ≫ G.map (homOfLE (inf_le_right : Wi ≤ W2)) with hf
              set g := B.hom with hg
              have hφ : f.φ = g.φ := by
                apply ObjectProperty.hom_ext
                ext C x
                have hfac : (X.homOfLE (inf_le_right : Wi ≤ W2)) ≫ W2.ι = Wi.ι :=
                  IsOpenImmersion.lift_fac _ _ _
                have hpsi : psi_phi.hom.app C x ≫ Wi.ι =
                    pt (yoneda.obj X) ((E.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) :=
                  IsOpenImmersion.lift_fac _ _ _
                have hB : B.hom.φ.hom.app C x ≫ W2.ι =
                    pt (yoneda.obj X) ((E.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
                  have h1 := hTG W2 C (B.hom.φ.hom.app C x)
                  have h2 := hom_eq (yoneda.obj X) (B.hom.α C x).hom
                  exact (h2.trans h1).symm
                have hmono : CategoryTheory.Mono W2.ι := inferInstance
                change (psi.φ.hom.app C x) ≫ (X.homOfLE (inf_le_right : Wi ≤ W2)) =
                  B.hom.φ.hom.app C x
                rw [hpsiφ]
                exact hmono.right_cancellation _ _ (by
                  rw [Category.assoc, hfac, hpsi, hB])
              exact EtaleSiteHom.ext_α hφ (fun C x => by
                rcases f with ⟨φ1, iso1⟩
                rcases g with ⟨φ2, iso2⟩
                dsimp at hφ
                subst hφ
                exact heq_of_eq ((hsub _ _ _).elim _ _))
            let Wis : AsSmall.{u + 1} X.Opens := AsSmall.up.obj Wi
            let Ws : StructuredArrow E F := StructuredArrow.mk psi
            exact ⟨Ws,
              StructuredArrow.homMk (AsSmall.up.map (homOfLE (inf_le_left : Wi ≤ W1))) hcompatA,
              StructuredArrow.homMk (AsSmall.up.map (homOfLE (inf_le_right : Wi ≤ W2))) hcompatB,
              trivial⟩
          cone_maps := by
            intro X Y f g
            have hright : f.right = g.right := by
              obtain ⟨a⟩ := f.right
              obtain ⟨b⟩ := g.right
              have hdown : a = b := Subsingleton.elim _ _
              exact congr_arg ULift.up hdown
            have h2 : f = g := StructuredArrow.ext f g hright
            exact ⟨X, 𝟙 X, by rw [h2]⟩
          nonempty := ⟨W⟩ }

end HodgeAtoms.SchemeEtaleZariski
