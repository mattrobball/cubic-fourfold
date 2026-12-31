module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_line
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Transport the normalized marked section through the ambient square.
The same base arrow K compares an arbitrary test and its origin. -/
theorem bigJFixed_loop_side {R Y B C M D N : Type*}
    [Category R] [Groupoid Y] [Groupoid B] [Quiver.IsThin B] [Category C] [Category M]
    [Category D] [Category N]
    (v : Y ⥤ C) (p : C ⥤ M) (f : Y ⥤ B) (l : B ⥤ M) (c : v ⋙ p ⟶ f ⋙ l)
    (b : R ⥤ B) (w : R ⥤ C) (β : b ⋙ l ⟶ w ⋙ p)
    (h : C ⥤ D) (g : M ⥤ N) (q : D ⥤ N) (y : h ⋙ q ⟶ p ⋙ g)
    (d : (v ⋙ h) ⋙ q ⟶ f ⋙ l ⋙ g)
    (hd : ∀ t, d.app t = y.app (v.obj t) ≫ g.map (c.app t))
    {x x' t t' o a : Y} {s s' z : R} {r : B} {u : C} {n : N}
    (i : t ⟶ x) (j : t' ⟶ o) (k : o ⟶ a) (E : x' ⟶ a)
    (L : f.obj t ⟶ r) (L' : f.obj t' ⟶ r)
    (F : f.obj x ⟶ b.obj s) (F' : f.obj x' ⟶ b.obj s') (ρ : s' ⟶ z)
    (e : v.obj a ⟶ w.obj z) (ζ : w.obj z ⟶ u) (δ : g.obj (p.obj u) ⟶ n)
    (χ : p.obj (v.obj x) ⟶ p.obj (w.obj s))
    (χ' : p.obj (v.obj x') ⟶ p.obj (w.obj s'))
    (η : v.obj x' ⟶ w.obj z)
    (hχ : χ = c.app x ≫ l.map F ≫ β.app s)
    (hχ' : χ' = c.app x' ≫ l.map F' ≫ β.app s')
    (hη : η = v.map E ≫ e)
    (hn : χ' ≫ p.map (w.map ρ) = p.map η) :
    ∃ K : g.obj (l.obj r) ⟶ n,
      (d.app t' ≫ g.map (l.map L')) ≫ K =
        q.map (h.map (v.map j)) ≫ q.map (h.map (v.map k ≫ e ≫ ζ)) ≫ y.app u ≫ δ ∧
      ∀ m : s ⟶ z, q.map (h.map (v.map i)) ≫
        y.app (v.obj x) ≫ g.map (χ ≫ p.map (w.map m) ≫ p.map ζ) ≫ δ =
          (d.app t ≫ g.map (l.map L)) ≫ K := by
  subst χ χ' η
  obtain ⟨K,hK,H⟩ := bigJFixed_origin_normalized v p f l c b w β i (j ≫ k ≫ inv E)
    L L' F F' ρ (v.map E ≫ e) hn
  have nat {a b : C} (m : a ⟶ b) : q.map (h.map m) ≫ y.app b =
      y.app a ≫ g.map (p.map m) := y.naturality m
  refine ⟨g.map K ≫ g.map (p.map ζ) ≫ δ,?_,?_⟩
  · rw [hd, ← Category.assoc (q.map _), ← q.map_comp, ← h.map_comp, ← Category.assoc (q.map _),nat]
    have he : v.map (j ≫ k ≫ inv E) ≫ v.map E ≫ e = v.map j ≫ v.map k ≫ e := by
      rw [← Category.assoc,← v.map_comp]
      simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id,Functor.map_comp]
    rw [he] at hK
    have hK' := congrArg g.map hK
    simpa only [Functor.map_comp,Category.assoc] using
      congrArg (fun m => y.app (v.obj t') ≫ m ≫ g.map (p.map ζ) ≫ δ) hK'
  · intro m
    rw [hd,← Category.assoc,nat]
    simpa only [Functor.map_comp,Category.assoc] using
      congrArg (fun a => y.app (v.obj t) ≫ g.map a ≫ g.map (p.map ζ) ≫ δ) (H m)
end HodgeAtoms.Stack
