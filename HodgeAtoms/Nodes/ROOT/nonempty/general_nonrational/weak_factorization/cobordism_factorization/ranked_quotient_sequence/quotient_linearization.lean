module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
  CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- A morphism between pullbacks which is compatible with an epimorphism `s` and satisfies the
unit law on the source of `s` also satisfies it on the target. -/
private theorem unitLaw_of_epi {P X : Scheme} (a q : P ⟶ X) (u : X ⟶ P)
    (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X) {M N : X.Modules} (s : M ⟶ N) [Epi s]
    (φ : (pullback a).obj M ⟶ (pullback q).obj M)
    (θ : (pullback a).obj N ⟶ (pullback q).obj N)
    (h : (pullback a).map s ≫ θ = φ ≫ (pullback q).map s)
    (law : (pullbackId X).inv.app M ≫ (pullbackCongr hua.symm).hom.app M ≫
      (pullbackComp u a).inv.app M ≫ (pullback u).map φ ≫
      (pullbackComp u q).hom.app M ≫ (pullbackCongr huq).hom.app M ≫
      (pullbackId X).hom.app M = 𝟙 M) :
    (pullbackId X).inv.app N ≫ (pullbackCongr hua.symm).hom.app N ≫
      (pullbackComp u a).inv.app N ≫ (pullback u).map θ ≫
      (pullbackComp u q).hom.app N ≫ (pullbackCongr huq).hom.app N ≫
      (pullbackId X).hom.app N = 𝟙 N := by
  let α : 𝟭 X.Modules ⟶ pullback a ⋙ pullback u :=
    (pullbackId X).inv ≫ (pullbackCongr hua.symm).hom ≫ (pullbackComp u a).inv
  let β : pullback q ⋙ pullback u ⟶ 𝟭 X.Modules :=
    (pullbackComp u q).hom ≫ (pullbackCongr huq).hom ≫ (pullbackId X).hom
  have hM : α.app M ≫ (pullback u).map φ ≫ β.app M = 𝟙 M := by
    simpa only [α, β, NatTrans.comp_app, Category.assoc] using law
  have hN : α.app N ≫ (pullback u).map θ ≫ β.app N = 𝟙 N := by
    rw [← cancel_epi s, Category.comp_id]
    have h1 : s ≫ α.app N = α.app M ≫ (pullback u).map ((pullback a).map s) :=
      α.naturality s
    have h2 : (pullback u).map ((pullback q).map s) ≫ β.app N = β.app M ≫ s :=
      β.naturality s
    have h3 : (pullback u).map ((pullback a).map s) ≫ (pullback u).map θ =
        (pullback u).map φ ≫ (pullback u).map ((pullback q).map s) := by
      rw [← Functor.map_comp, ← Functor.map_comp, h]
    calc s ≫ α.app N ≫ (pullback u).map θ ≫ β.app N
        = α.app M ≫ ((pullback u).map ((pullback a).map s) ≫ (pullback u).map θ) ≫
            β.app N := by
          rw [← Category.assoc s, h1]
          simp only [Category.assoc]
      _ = (α.app M ≫ (pullback u).map φ ≫ β.app M) ≫ s := by
          rw [h3]
          simp only [Category.assoc]
          rw [h2]
      _ = s := by
          rw [hM]
          exact Category.id_comp s
  simpa only [α, β, NatTrans.comp_app, Category.assoc] using hN

/-- The analogue of `unitLaw_of_epi` for the cocycle law. -/
private theorem cocycleLaw_of_epi {P X V : Scheme} (a q : P ⟶ X) (m b r : V ⟶ P)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    {M N : X.Modules} (s : M ⟶ N) [Epi s]
    (φ : (pullback a).obj M ⟶ (pullback q).obj M)
    (θ : (pullback a).obj N ⟶ (pullback q).obj N)
    (h : (pullback a).map s ≫ θ = φ ≫ (pullback q).map s)
    (law : (pullbackComp m a).inv.app M ≫ (pullback m).map φ ≫
        (pullbackComp m q).hom.app M ≫ (pullbackCongr hmq).hom.app M =
      (pullbackCongr hma).hom.app M ≫ (pullbackComp b a).inv.app M ≫
        (pullback b).map φ ≫ (pullbackComp b q).hom.app M ≫
        (pullbackCongr hbq).hom.app M ≫ (pullbackComp r a).inv.app M ≫
        (pullback r).map φ ≫ (pullbackComp r q).hom.app M) :
    (pullbackComp m a).inv.app N ≫ (pullback m).map θ ≫
        (pullbackComp m q).hom.app N ≫ (pullbackCongr hmq).hom.app N =
      (pullbackCongr hma).hom.app N ≫ (pullbackComp b a).inv.app N ≫
        (pullback b).map θ ≫ (pullbackComp b q).hom.app N ≫
        (pullbackCongr hbq).hom.app N ≫ (pullbackComp r a).inv.app N ≫
        (pullback r).map θ ≫ (pullbackComp r q).hom.app N := by
  have push : ∀ {W : Scheme} (f : W ⟶ P),
      (pullback f).map ((pullback a).map s) ≫ (pullback f).map θ =
        (pullback f).map φ ≫ (pullback f).map ((pullback q).map s) := by
    intro W f
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  let α : pullback (m ≫ a) ⟶ pullback a ⋙ pullback m := (pullbackComp m a).inv
  let β : pullback q ⋙ pullback m ⟶ pullback (r ≫ q) :=
    (pullbackComp m q).hom ≫ (pullbackCongr hmq).hom
  let g1 : pullback (m ≫ a) ⟶ pullback a ⋙ pullback b :=
    (pullbackCongr hma).hom ≫ (pullbackComp b a).inv
  let g2 : pullback q ⋙ pullback b ⟶ pullback a ⋙ pullback r :=
    (pullbackComp b q).hom ≫ (pullbackCongr hbq).hom ≫ (pullbackComp r a).inv
  let g3 : pullback q ⋙ pullback r ⟶ pullback (r ≫ q) := (pullbackComp r q).hom
  have hM : α.app M ≫ (pullback m).map φ ≫ β.app M =
      g1.app M ≫ (pullback b).map φ ≫ g2.app M ≫ (pullback r).map φ ≫ g3.app M := by
    simpa only [α, β, g1, g2, g3, NatTrans.comp_app, Category.assoc] using law
  have hN : α.app N ≫ (pullback m).map θ ≫ β.app N =
      g1.app N ≫ (pullback b).map θ ≫ g2.app N ≫ (pullback r).map θ ≫ g3.app N := by
    rw [← cancel_epi ((pullback (m ≫ a)).map s)]
    have hα : (pullback (m ≫ a)).map s ≫ α.app N =
        α.app M ≫ (pullback m).map ((pullback a).map s) := α.naturality s
    have hβ : (pullback m).map ((pullback q).map s) ≫ β.app N =
        β.app M ≫ (pullback (r ≫ q)).map s := β.naturality s
    have hg1 : (pullback (m ≫ a)).map s ≫ g1.app N =
        g1.app M ≫ (pullback b).map ((pullback a).map s) := g1.naturality s
    have hg2 : (pullback b).map ((pullback q).map s) ≫ g2.app N =
        g2.app M ≫ (pullback r).map ((pullback a).map s) := g2.naturality s
    have hg3 : (pullback r).map ((pullback q).map s) ≫ g3.app N =
        g3.app M ≫ (pullback (r ≫ q)).map s := g3.naturality s
    have left : (pullback (m ≫ a)).map s ≫ α.app N ≫ (pullback m).map θ ≫ β.app N =
        (α.app M ≫ (pullback m).map φ ≫ β.app M) ≫ (pullback (r ≫ q)).map s := by
      rw [reassoc_of% hα, reassoc_of% (push m), hβ]
      simp only [Category.assoc]
    have right : (pullback (m ≫ a)).map s ≫ g1.app N ≫ (pullback b).map θ ≫ g2.app N ≫
          (pullback r).map θ ≫ g3.app N =
        (g1.app M ≫ (pullback b).map φ ≫ g2.app M ≫ (pullback r).map φ ≫ g3.app M) ≫
          (pullback (r ≫ q)).map s := by
      rw [reassoc_of% hg1, reassoc_of% (push b), reassoc_of% hg2, reassoc_of% (push r), hg3]
      simp only [Category.assoc]
    rw [left, right, hM]
  simpa only [α, β, g1, g2, g3, NatTrans.comp_app, Category.assoc] using hN

/-- A quotient `s : M ⟶ N` of a linearized coherent sheaf, for which an isomorphism
`a^* N ≅ q^* N` is compatible with the linearization of `M`, is linearized by that
isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.quotient_linearization"]
theorem CoherentLinearizationGeneral.exists_of_quotient
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] {M N : X.Modules}
    (lin : CoherentLinearizationGeneral (G := G) p M) (s : M ⟶ N) [Epi s]
    (hN : SheafOfModules.IsCoherent N)
    (θ : (pullback ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))).obj N ≅
      (pullback ((Over.forget S).map (snd G (Over.mk p)))).obj N)
    (h : (pullback ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))).map s ≫
        θ.hom =
      lin.pullbackIso.hom ≫
        (pullback ((Over.forget S).map (snd G (Over.mk p)))).map s) :
    ∃ lin' : CoherentLinearizationGeneral (G := G) p N, lin'.pullbackIso = θ := by
  obtain ⟨a, ha⟩ : ∃ a : (Over.forget S).obj (G ⊗ Over.mk p) ⟶ (Over.forget S).obj (Over.mk p),
      a = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (Over.forget S).obj (G ⊗ Over.mk p) ⟶ (Over.forget S).obj (Over.mk p),
      q = (Over.forget S).map (snd G (Over.mk p)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : (Over.forget S).obj (Over.mk p) ⟶ (Over.forget S).obj (G ⊗ Over.mk p),
      u = (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p),
      m = (Over.forget S).map (μ[G] ▷ (Over.mk p)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p),
      b = (Over.forget S).map
        ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk p) ⟶
      (Over.forget S).obj (G ⊗ Over.mk p),
      r = (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))) :=
    ⟨_, rfl⟩
  have hua : u ≫ a = 𝟙 ((Over.forget S).obj (Over.mk p)) := by
    rw [hu, ha, ← Functor.map_comp, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  have huq : u ≫ q = 𝟙 ((Over.forget S).obj (Over.mk p)) := by
    rw [hu, hq, ← Functor.map_comp, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd,
      CategoryTheory.Functor.map_id]
  have hma : m ≫ a = b ≫ a := by
    rw [hm, ha, hb, ← Functor.map_comp, ← Functor.map_comp, ModObj.mul_smul_self, Category.assoc]
  have hbq : b ≫ q = r ≫ a := by
    rw [hb, hq, hr, ha, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, whiskerLeft_snd,
      Category.assoc]
  have hmq : m ≫ q = r ≫ q := by
    rw [hm, hq, hr, ← Functor.map_comp, ← Functor.map_comp, whiskerRight_snd, Category.assoc,
      associator_hom_snd_snd]
  obtain ⟨φ, hC, unit, cocycle⟩ :=
    CoherentLinearizationGeneral.laws_of_eq p ha hq hu hm hb hr hua huq hma hbq hmq lin
  obtain ⟨θ', hθ, hφ⟩ := hC
    (fun a' q' ψ => ∃ θ' : (pullback a').obj N ≅ (pullback q').obj N,
      HEq θ' θ ∧ (pullback a').map s ≫ θ'.hom = ψ.hom ≫ (pullback q').map s)
    ⟨θ, HEq.rfl, h⟩
  obtain ⟨lin', hlin'⟩ := CoherentLinearizationGeneral.exists_of_laws p ha hq hu hm hb hr
    hua huq hma hbq hmq hN θ'
    (unitLaw_of_epi a q u hua huq s φ.hom θ'.hom hφ unit)
    (cocycleLaw_of_epi a q m b r hma hbq hmq s φ.hom θ'.hom hφ cocycle)
  exact ⟨lin', eq_of_heq (hlin' (fun _ _ ψ => HEq ψ θ) hθ)⟩

end HodgeAtoms
